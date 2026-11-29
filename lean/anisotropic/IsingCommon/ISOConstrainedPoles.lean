import IsingCommon.ISOConstrainedDamping

/-! On a fixed positive tilt, the full signed kernel denominator at a real
energy vanishes exactly at the constant tuples with both grid conditions
of (7). The necessity uses the actual product estimate for every label. -/
namespace LinIsing.ISO
noncomputable section
open Set Filter Complex Metric
open scoped Topology BigOperators

theorem constrained_center_const {n : ℕ} (hn : 0<n) (x q : ℝ) :
    constrainedCenter x (fun _ : Fin n => q)=contourProfile x q := by
  have hn' : (n:ℝ)≠0 := by exact_mod_cast hn.ne'
  simp only [constrainedCenter,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp

theorem constant_graph_pole_iff {n : ℕ} (hn : 0<n) (σ : Sign) {x q : ℝ} (hx : 0<x) (h₂ : x<2)
    (hq : |q|<endpointAngle x) (v : ℝ) :
    1-signValue σ*constrainedRootProduct x v (fun _ : Fin n => q) (x:ℂ)=0 ↔ onGrid σ n (boundaryPhase x q) := by
  let ψ := boundaryPhase x q
  have hp := interior_phase hx h₂ hq
  have hs : (x:ℂ)-cos (q:ℂ)=(Real.cos ψ:ℂ) := by rw [←Complex.ofReal_cos,hp.2.2,Complex.ofReal_sub]
  have hu : transferAt ((x:ℂ),(q:ℂ))=(anglePoint (ψ:ℂ))⁻¹ := by
    rw [transferAt,hs,(sheetRoot_at_oscillator hp.1 hp.2.1).self_of_nhds,upperRoot_at_angle_exp hp.1 hp.2.1,Complex.exp_neg]; rfl
  have hg (i : Fin n) : constrainedGraph x v (fun _ : Fin n => q) i=(q:ℂ) := by
    simp [constrainedGraph,deformedAngle,constrained_center_const hn]
  have hc : constrainedRootProduct x v (fun _ : Fin n => q) (x:ℂ)=(anglePoint (ψ:ℂ)^n)⁻¹ := by
    simp only [constrainedRootProduct,hg,hu,Fin.prod_const,inv_pow]
  have hnz : anglePoint (ψ:ℂ)^n≠0 := pow_ne_zero _ (exp_ne_zero _)
  rw [hc,←div_eq_mul_inv,sub_eq_zero,eq_div_iff hnz,one_mul]
  rfl

theorem constrained_real_pole_locus {n : ℕ} (hn : 0<n) {σ : Sign} {x : ℝ} (hx : 0<x) (h₂ : x<2)
    (hno : ∀ θ, onGrid σ n θ → x≠1+Real.cos θ) :
    ∃ s>0, ∀ v∈Ioc 0 s, ∀ r∈signedAngleCube σ n,
      1-signValue σ*constrainedRootProduct x v r (x:ℂ)=0 ↔
        ∃ q : ℝ, isCollision σ x n q ∧ r=fun _ => q := by
  obtain ⟨s,hs,a,ha,h⟩ := physical_constrained_damping hn hx h₂ hno
  refine ⟨s,hs,?_⟩
  intro v hv r hr
  constructor
  · intro hzero
    let c := constrainedCenter x r
    have hc : |c|<endpointAngle x := constrained_center_strict hn hx h₂ hno hr
    have hnorm : ‖constrainedRootProduct x v r (x:ℂ)‖=1 := by
      have he := congrArg norm (sub_eq_zero.mp hzero)
      cases σ <;> simpa [signValue] using he.symm
    have hd := h r hr v ⟨hv.1.le,hv.2⟩ 0 ⟨le_rfl,hs.le⟩
    rw [energyHeight_zero,hnorm,Real.log_one,neg_zero,mul_zero,zero_add] at hd
    have hw : (∑ i,(r i-c)^2)=0 := by
      apply le_antisymm _ (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
      by_contra! hpos
      exact (mul_pos ha (mul_pos hv.1 hpos)).not_ge hd
    have he (i : Fin n) : r i=c := by
      have hq := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (r i-c))).mp hw i (Finset.mem_univ i)
      nlinarith
    have hconst : r=fun _ => c := funext he
    have hchar : ∏ i,anglePoint (r i:ℂ)=signValue σ := hr.2
    have hq : onGrid σ n c := by simpa only [he,Fin.prod_const,anglePoint,onGrid] using hchar
    have hzero' : 1-signValue σ*constrainedRootProduct x v (fun _ : Fin n => c) (x:ℂ)=0 := by
      exact congrArg (fun t => 1-signValue σ*constrainedRootProduct x v t (x:ℂ)) hconst.symm |>.trans hzero
    exact ⟨c,⟨hc,hq,(constant_graph_pole_iff hn σ hx h₂ hc v).mp hzero'⟩,hconst⟩
  · rintro ⟨q,hq,rfl⟩
    exact (constant_graph_pole_iff hn σ hx h₂ hq.1 v).mpr hq.2.2

end
end LinIsing.ISO
