import IsingCommon.ISOSmallerOrders
import IsingCommon.ISOFiniteParticleBounds
import IsingCommon.ISOEndpoint
import IsingCommon.ISOMesh

/-! The physical head contains the genuine least particle exactly once.
Every remaining physical order below it extends across x; every order
above it has the integrable radial exponent, at every derivative used. -/
namespace LinIsing.ISO
noncomputable section
open Set Filter Complex Metric
open scoped Topology BigOperators

def headIndices (p : Phase) (K : ℕ) : Finset ℕ :=
  (Finset.range (K+1)).filter (fun i => particleNumber p i≤K)

theorem head_index_of_order {p : Phase} {n K : ℕ} (hn : physicalOrder p n) (hK : n≤K) :
    ∃ i∈headIndices p K,particleNumber p i=n := by
  have hi : ∃ i,particleNumber p i=n := by
    cases p with
    | high =>
      change 0<n ∧ n%2=1 at hn
      exact ⟨n/2,show 2*(n/2)+1=n by omega⟩
    | low =>
      change 0<n ∧ n%2=0 at hn
      exact ⟨n/2-1,show 2*(n/2-1+1)=n by omega⟩
  obtain ⟨i,hi⟩ := hi
  have hle : i≤particleNumber p i := by cases p <;> simp [particleNumber] <;> omega
  exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),(by simpa only [hi] using hK)⟩,hi⟩

theorem full_jet_at_one_head_index (p : Phase) (σ : Sign) {i K : ℕ} (hi : i∈headIndices p K)
    (j : ℕ) {E : ℂ} (hE : E∈slitEnergySet) :
    iteratedDeriv j (fullEnergy p σ) E=iteratedDeriv j (particleCoefficient σ (particleNumber p i)) E+
      (∑ l∈(headIndices p K).erase i,iteratedDeriv j (particleCoefficient σ (particleNumber p l)) E)+
      iteratedDeriv j (tailEnergy p σ K) E := by
  classical
  have hf : finiteParticleHead p σ K=fun z => ∑ l∈headIndices p K,particleCoefficient σ (particleNumber p l) z := by
    funext z
    simp only [finiteParticleHead,headIndices,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro l _
    by_cases h : particleNumber p l≤K
    · simp [h,Nat.not_lt.mpr h]
    · simp [h,lt_of_not_ge h]
  have hd := iteratedDeriv_fun_sum (I:=headIndices p K) (f:=fun l => particleCoefficient σ (particleNumber p l))
    (n:=j) (x:=E) (fun l _ => (physical_particle_slit_analytic (physical_phase_order_positive p l) σ E hE).contDiffAt)
  rw [physical_jet_head_tail_split p σ K j hE,hf,hd]
  exact congrArg (·+iteratedDeriv j (tailEnergy p σ K) E) (Finset.add_sum_erase (headIndices p K)
    (fun l => iteratedDeriv j (particleCoefficient σ (particleNumber p l)) E) hi).symm

theorem other_particle_bound {p : Phase} {σ : Sign} {x : ℝ} {n N j : ℕ} (hx : admittedGridEnergy p σ x)
    (hn : leastResonantOrder p σ x n) (hN : physicalOrder p N) (hne : N≠n) (hj : j≤criticalOrder n) :
    ∀ᶠ (ε : ℝ) in 𝓝[>] (0:ℝ),boundedOnRay (iteratedDeriv j (particleCoefficient σ N)) x ε := by
  obtain ⟨h0,h2⟩ := admitted_energy_interval hx
  have hn2 := least_order_at_least_two hx hn
  have hno := no_grid_endpoint_any_order hx σ N hN.1
  rcases lt_or_gt_of_ne hne with hlt|hgt
  · have ha := order_without_collision_extension hN.1 σ h0 h2 hno
      (fun q hq => smaller_orders_nonresonant hn hlt ⟨hN,q,hq⟩)
    obtain ⟨g,R,hR,hg,he⟩ := ha
    filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with ε hε
    exact ray_bound_from_upper_extension hε hR hg he j
  · have he := higher_orders_integrable_exponent hn2 hgt
    have hs : -1<radialExponent N (j+1) := by unfold radialExponent at he ⊢; omega
    cases N with
    | zero => omega
    | succ m => exact complete_subcritical_particle_bound (by omega) σ h0 h2 hno (fun _ _ => hs)

theorem least_particle_bounds {p : Phase} {σ : Sign} {x : ℝ} {n : ℕ} (hx : admittedGridEnergy p σ x)
    (hn : leastResonantOrder p σ x n) :
    ∀ᶠ (ε : ℝ) in 𝓝[>] (0:ℝ),
      Tendsto (fun t : ℝ => (phaseRotation (derivativePhase n (criticalOrder n) (1+(ε:ℂ)*I))*
        iteratedDeriv (criticalOrder n) (particleCoefficient σ n) (ray x ε t)).re) (𝓝[>] 0) atTop ∧
      ∀ j<criticalOrder n,boundedOnRay (iteratedDeriv j (particleCoefficient σ n)) x ε := by
  obtain ⟨h0,h2⟩ := admitted_energy_interval hx
  have hn2 := least_order_at_least_two hx hn
  have hno := no_grid_endpoint_any_order hx σ n hn.1.1.1
  cases n with
  | zero => omega
  | succ m =>
    have hm : 0<m := by omega
    have hd := complete_critical_particle_divergence hm σ h0 h2 hno hn.1.2
    have hl (j : ℕ) (hj : j∈Finset.range (criticalOrder (m+1))) :=
      complete_subcritical_particle_bound hm σ h0 h2 hno (j:=j) (fun _ _ =>
        lower_poles_integrable_exponent hn2 (Nat.succ_le_of_lt (Finset.mem_range.mp hj)))
    filter_upwards [hd,(Filter.eventually_all_finset _).mpr hl] with ε hε hL
    exact ⟨hε,fun j hj => hL j (Finset.mem_range.mpr hj)⟩

end
end LinIsing.ISO
