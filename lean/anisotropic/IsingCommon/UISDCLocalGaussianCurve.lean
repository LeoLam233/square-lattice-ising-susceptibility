import IsingCommon.UISDCLocalPhysicalDensity
import IsingCommon.UISDCPairLimits
import IsingCommon.UISDCResidueGeometry

/-! The complete angular pair is the Appendix A.1 limiting array on the
actual anisotropic physical fiber, including reflected and repeated angles.
A common imaginary translation resolves all angular reciprocal coincidences. -/
namespace LinIsing.UISDC.Negative
noncomputable section
open Set Filter Complex PhysicalResidues Cluster
open scoped Topology BigOperators

def negativeAngularNode (q : ℂ) := ISO.anglePoint ((Real.pi:ℂ)+q)
def negativeAngularRoot (φ : ℝ) (t B q : ℂ) := ISO.upperRoot (edgeSpectral φ (fun _ => B) t q)
def negativeFermionPair (φ : ℝ) (t B q w : ℂ) :=
  filledPair B (negativeAngularRoot φ t B q) (negativeAngularRoot φ t B w) (negativeAngularNode q) (negativeAngularNode w)

theorem actual_curve_equation (φ : ℝ) (t B q : ℂ) :
    ISO.solvesDispersion (transferW ((Real.cos φ:ℂ)+B*(t-1)) B (negativeAngularNode q)) (negativeAngularRoot φ t B q) := by
  have he : transferW ((Real.cos φ:ℂ)+B*(t-1)) B (negativeAngularNode q)=edgeSpectral φ (fun _ => B) t q := by
    unfold transferW ISO.spectralTrace negativeAngularNode edgeSpectral
    rw [ISO.anglePoint_trace,add_comm (Real.pi:ℂ) q,Complex.cos_add_pi]
    ring
  rw [he];exact ISO.upperRoot_solves _

theorem negative_pair_real (φ : ℝ) (t B : ℂ) (q w : ℝ) :
    negativeFermionPair φ t B q w=B*Angular.pair (Real.pi+q) (Real.pi+w) (negativeAngularRoot φ t B q) (negativeAngularRoot φ t B w) := by
  simpa only [negativeFermionPair,negativeAngularNode,ofReal_add] using filled_pair_angular B (u:=negativeAngularRoot φ t B q) (v:=negativeAngularRoot φ t B w) (Real.pi+q) (Real.pi+w)

theorem negative_ordinary_entry (φ : ℝ) (t B q w : ℂ)
    (hu : 1-negativeAngularRoot φ t B q*negativeAngularRoot φ t B w≠0)
    (hz : 1-negativeAngularNode q*negativeAngularNode w≠0) :
    negativeFermionPair φ t B q w=rootKernel (negativeAngularNode q) (negativeAngularNode w)*rootKernel (negativeAngularRoot φ t B q) (negativeAngularRoot φ t B w) :=
  weighted_pair_factor (actual_curve_equation φ t B q) (actual_curve_equation φ t B w) (Complex.exp_ne_zero _) (Complex.exp_ne_zero _) hu hz

theorem translated_node_norm (q ε : ℝ) : ‖negativeAngularNode ((q:ℂ)+(ε:ℂ)*I)‖=Real.exp (-ε) := by
  unfold negativeAngularNode ISO.anglePoint
  rw [Complex.norm_exp]
  congr 1
  simp [Complex.mul_re,Complex.mul_im]

theorem physical_angular_pair_limit {n : ℕ} (φ : ℝ) (t B : ℂ) (q : Fin n→ℝ) {M δ : ℝ}
    (hd : 0<δ) (hU : ∀ i,‖negativeAngularRoot φ t B (q i)‖≤M)
    (hD : ∀ i j,δ≤‖1-negativeAngularRoot φ t B (q i)*negativeAngularRoot φ t B (q j)‖)
    (hP : ∀ i j,i≠j→‖negativeFermionPair φ t B (q i) (q j)‖≤M)
    (ha : ∀ i,ContinuousAt (negativeAngularRoot φ t B) (q i:ℂ)) :
    isPairLimit M δ (fun i j => negativeFermionPair φ t B (q i) (q j)) := by
  let u := negativeAngularRoot φ t B
  let P := negativeFermionPair φ t B
  let a := fun (ε : ℝ) (i : Fin n) => (q i:ℂ)+(ε:ℂ)*I
  let U := fun ε i => u (a ε i)
  let Z := fun ε i => negativeAngularNode (a ε i)
  let H := fun ε i j => P (a ε i) (a ε j)
  have hshift (i : Fin n) : Tendsto (fun ε : ℝ => a ε i) (𝓝 0) (𝓝 (q i:ℂ)) := by
    have h : Continuous (fun ε : ℝ => a ε i) := by dsimp [a];fun_prop
    simpa only [a,ofReal_zero,zero_mul,add_zero] using (h.continuousAt (x:=0)).tendsto
  have hu (i : Fin n) : Tendsto (fun ε => U ε i) (𝓝 0) (𝓝 (u (q i))) := (ha i).tendsto.comp (hshift i)
  have hz (i : Fin n) : Tendsto (fun ε => Z ε i) (𝓝 0) (𝓝 (negativeAngularNode (q i))) := by
    have hc : Continuous negativeAngularNode := by unfold negativeAngularNode ISO.anglePoint;fun_prop
    exact hc.continuousAt.tendsto.comp (hshift i)
  have ht (i j : Fin n) : Tendsto (fun ε => 1-U ε i*U ε j) (𝓝 0) (𝓝 (1-u (q i)*u (q j))) := tendsto_const_nhds.sub ((hu i).mul (hu j))
  have hne (i j : Fin n) : 1-u (q i)*u (q j)≠0 := norm_pos_iff.mp (hd.trans_le (hD i j))
  have hp (i j : Fin n) : Tendsto (fun ε => H ε i j) (𝓝 0) (𝓝 (P (q i) (q j))) := by
    have hdZ := mul_ne_zero (Complex.exp_ne_zero (((Real.pi:ℂ)+(q i:ℂ))*I)) (Complex.exp_ne_zero (((Real.pi:ℂ)+(q j:ℂ))*I))
    have h := (((hu i).mul (hu j)).neg.div ((hz i).mul (hz j)) hdZ).mul ((((hz i).sub (hz j)).div (ht i j) (hne i j)).pow 2)
    exact h.const_mul B
  let Q := (fun ε : ℝ => (U ε,H ε))
  have hlim : Tendsto Q (𝓝[>] 0) (𝓝 ((fun i => u (q i)),fun i j => P (q i) (q j))) :=
    ((tendsto_pi_nhds.mpr hu).prodMk_nhds (tendsto_pi_nhds.mpr (fun i => tendsto_pi_nhds.mpr (hp i)))).mono_left nhdsWithin_le_nhds
  refine ⟨fun i => u (q i),hU,hD,hP,mem_closure_of_tendsto hlim ?_⟩
  have hgap : ∀ᶠ ε : ℝ in 𝓝[>] 0,∀ i j,1-U ε i*U ε j≠0 := by
    apply eventually_all.mpr;intro i
    apply eventually_all.mpr;intro j
    exact ((ht i j).eventually_ne (hne i j)).filter_mono nhdsWithin_le_nhds
  filter_upwards [hgap,self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with ε hgap hε
  have hpos : 0<ε := hε
  have hZ (i j : Fin n) : 1-Z ε i*Z ε j≠0 := by
    intro h
    have he := congrArg norm (sub_eq_zero.mp h)
    change ‖(1:ℂ)‖=‖negativeAngularNode ((q i:ℂ)+(ε:ℂ)*I)*negativeAngularNode ((q j:ℂ)+(ε:ℂ)*I)‖ at he
    rw [norm_one,norm_mul,translated_node_norm,translated_node_norm,←Real.exp_add,eq_comm,Real.exp_eq_one_iff] at he
    linarith
  exact ⟨Z ε,hZ,fun i j _ => negative_ordinary_entry φ t B _ _ (hgap i j) (hZ i j)⟩

end
end LinIsing.UISDC.Negative
