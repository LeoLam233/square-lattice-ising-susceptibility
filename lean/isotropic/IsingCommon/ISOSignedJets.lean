import IsingCommon.ISOEnergySymmetry
import Mathlib.Analysis.Calculus.Deriv.Star

/-! Reflect the real physical energy jets across each side of the slit.
The approach functions remain the images of the single ray of Proposition 3. -/
namespace LinIsing.ISO
noncomputable section
open Set Filter Complex Metric
open scoped Topology BigOperators ComplexConjugate

def jetGrowth (f : ℂ → ℂ) (γ : ℝ → ℂ) (k : ℕ) : Prop :=
  Tendsto (fun t => ‖iteratedDeriv k f (γ t)‖) (𝓝[>] (0:ℝ)) atTop ∧
    ∀ j<k,∃ B : ℝ,∀ᶠ t in 𝓝[>] (0:ℝ),‖iteratedDeriv j f (γ t)‖≤B

theorem iterated_conjugated (f : ℂ → ℂ) (j : ℕ) :
    iteratedDeriv j (conj ∘ f ∘ conj)=conj ∘ iteratedDeriv j f ∘ conj := by
  induction j with
  | zero => simp
  | succ j ih => simp only [iteratedDeriv_succ,ih,deriv_conj_conj]

theorem full_jet_conjugation (p : Phase) (σ : Sign) {E : ℂ} (hE : E∈slitEnergySet) (j : ℕ) :
    iteratedDeriv j (fullEnergy p σ) (conj E)=conj (iteratedDeriv j (fullEnergy p σ) E) := by
  let f := fullEnergy p σ
  have h : f=ᶠ[𝓝 (conj E)] conj ∘ f ∘ conj := Filter.eventually_of_mem (slitEnergySet_open.mem_nhds (slit_conj hE)) (fun z hz => by
    change f z=conj (fullEnergy p σ (conj z)); rw [full_energy_conj p σ hz,Complex.conj_conj])
  have ht := h.iteratedDeriv_eq j
  simpa only [iterated_conjugated,Function.comp_apply,Complex.conj_conj] using ht

theorem full_jet_reflection_norm (p : Phase) {E : ℂ} (hE : E∈slitEnergySet) (j : ℕ) :
    ‖iteratedDeriv j (fullEnergy p .plus) (-E)‖=‖iteratedDeriv j (fullEnergy p (temperatureCharacter p)) E‖ := by
  have h : (fun z => fullEnergy p .plus (-z))=ᶠ[𝓝 E]
      (fun z => signValue (temperatureCharacter p)*fullEnergy p (temperatureCharacter p) z) :=
    Filter.eventually_of_mem (slitEnergySet_open.mem_nhds hE) (fun _ hz => full_energy_reflection p hz)
  have ht := congrArg norm (h.iteratedDeriv_eq j)
  simpa only [iteratedDeriv_comp_neg,smul_eq_mul,iteratedDeriv_const_mul_field,norm_mul,norm_pow,norm_neg,norm_one,one_pow,norm_signValue,one_mul] using ht

def signedBoundaryEnergy (neg : Bool) (x : ℝ) : ℝ := if neg then -x else x

def criticalCharacter (p : Phase) (neg : Bool) : Sign := if neg then temperatureCharacter p else .plus

theorem critical_character_admitted (p : Phase) (neg : Bool) : admittedSign p (criticalCharacter p neg) := by
  cases p <;> cases neg <;> simp [criticalCharacter,temperatureCharacter,admittedSign]

def signedPoint (neg upper : Bool) (z : ℂ) : ℂ :=
  let w := if neg then -conj z else z
  if upper then w else conj w

def energyHalf (upper : Bool) : Set ℂ := {z | if upper then 0<z.im else z.im<0}

theorem signed_approach (neg upper : Bool) (x : ℝ) {ε : ℝ} (he : 0<ε) :
    Tendsto (fun t => signedPoint neg upper (ray x ε t)) (𝓝[>] (0:ℝ)) (𝓝[energyHalf upper] (signedBoundaryEnergy neg x:ℂ)) := by
  have hv := tilted_ray_upper (x:=x) he
  have hc : Continuous (signedPoint neg upper) := by cases neg <;> cases upper <;> unfold signedPoint <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> fun_prop
  have h0 : signedPoint neg upper (x:ℂ)=(signedBoundaryEnergy neg x:ℂ) := by
    cases neg <;> cases upper <;> simp [signedPoint,signedBoundaryEnergy]
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨h0 ▸ hc.continuousAt.tendsto.comp (hv.mono_right nhdsWithin_le_nhds),?_⟩
  filter_upwards [hv.eventually (self_mem_nhdsWithin : openUpper∈𝓝[openUpper] (x:ℂ))] with t ht
  have hp : 0<(ray x ε t).im := ht
  cases neg <;> cases upper <;> simpa [signedPoint,energyHalf] using hp

theorem physical_signed_jet_norm (p : Phase) (neg upper : Bool) {E : ℂ} (hE : E∈slitEnergySet) (j : ℕ) :
    ‖iteratedDeriv j (fullEnergy p .plus) (signedPoint neg upper E)‖=
      ‖iteratedDeriv j (fullEnergy p (criticalCharacter p neg)) E‖ := by
  cases neg <;> cases upper <;> simp only [criticalCharacter,signedPoint,Bool.false_eq_true,ite_false,ite_true,map_neg,Complex.conj_conj] <;>
    simp only [full_jet_reflection_norm p hE,full_jet_reflection_norm p (slit_conj hE),full_jet_conjugation p _ hE,Complex.norm_conj]

theorem signed_resonance_growth (p : Phase) (neg upper : Bool) {x : ℝ} (hx : admittedGridEnergy p (criticalCharacter p neg) x) :
    ∃ n,leastResonantOrder p (criticalCharacter p neg) x n ∧ ∃ ε>0,
      Tendsto (fun t => signedPoint neg upper (ray x ε t)) (𝓝[>] (0:ℝ)) (𝓝[energyHalf upper] (signedBoundaryEnergy neg x:ℂ)) ∧
      jetGrowth (fullEnergy p .plus) (fun t => signedPoint neg upper (ray x ε t)) (criticalOrder n) := by
  obtain ⟨n,hn⟩ := admitted_grid_has_least_order hx
  obtain ⟨ε,he,hk,hL⟩ := physical_first_resonance p _ x hx n hn
  have hU := (tilted_ray_upper (x:=x) he).eventually (self_mem_nhdsWithin : openUpper∈𝓝[openUpper] (x:ℂ))
  have hjet j : (fun t => ‖iteratedDeriv j (fullEnergy p .plus) (signedPoint neg upper (ray x ε t))‖)=ᶠ[𝓝[>] (0:ℝ)]
      (fun t => ‖iteratedDeriv j (fullEnergy p (criticalCharacter p neg)) (ray x ε t)‖) := by
    filter_upwards [hU] with t ht
    exact physical_signed_jet_norm p neg upper (Or.inl (show 0<(ray x ε t).im from ht).ne') j
  refine ⟨n,hn,ε,he,signed_approach neg upper x he,hk.congr' (hjet _).symm,?_⟩
  intro j hj
  obtain ⟨C,hC⟩ := hL j hj
  exact ⟨C,(hjet j).le.trans hC⟩

end
end LinIsing.ISO
