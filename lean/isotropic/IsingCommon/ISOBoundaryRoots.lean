import IsingCommon.ISOGraphLift

/-! Boundary classification of actual upper transfer roots. Reciprocal
pairs with both energies on the undeformed real angular contour can
only consist of two copies of the branch root 1 (272–275). -/
namespace LinIsing.ISO
noncomputable section
open Set Filter Complex Metric
open scoped Topology

theorem dispersion_at_one {u : ℂ} (h : solvesDispersion 1 u) : u=1 := by
  have hq : (u-1)^2=0 := by unfold solvesDispersion at h; linear_combination h
  exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hq)

theorem sheetRoot_one : sheetRoot 1=1 := dispersion_at_one (sheetRoot_solves 1)

theorem diskRoot_tendsto_one : Tendsto diskRoot (𝓝 (1:ℂ)) (𝓝 1) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero' (g:=fun W : ℂ => Real.sqrt (2*‖W-1‖)) (Eventually.of_forall (fun _ => norm_nonneg _))
  · apply Eventually.of_forall; intro W
    have he := diskRoot_solves_all W
    have hq : (diskRoot W-1)^2=2*diskRoot W*(W-1) := by unfold solvesDispersion at he; linear_combination he
    have hh := congrArg norm hq
    simp only [norm_pow,norm_mul,Complex.norm_ofNat] at hh
    apply Real.le_sqrt_of_sq_le
    rw [hh]; nlinarith [mul_le_mul_of_nonneg_right (diskRoot_norm_le_one_all W) (norm_nonneg (W-1))]
  · have hc : Continuous (fun W : ℂ => Real.sqrt (2*‖W-1‖)) := by fun_prop
    simpa using hc.tendsto (1:ℂ)

theorem sheetRoot_continuous_one : ContinuousAt sheetRoot 1 := by
  have hp : ContinuousAt (fun z : ℂ => z^(2⁻¹:ℂ)) 0 :=
    continuousAt_cpow_const_of_re_pos (by simp) (by norm_num)
  have hR : ContinuousAt upperRoot 1 := by
    have h₀ : (1:ℂ)-1^2=0 := by norm_num
    have h : ContinuousAt (fun z : ℂ => (1-z^2)^(2⁻¹:ℂ)) 1 := hp.comp_of_eq (f:=fun z : ℂ => 1-z^2) (by fun_prop) h₀
    unfold upperRoot; fun_prop (disch := assumption)
  have hT : Tendsto upperRoot (𝓝 1) (𝓝 1) := by simpa only [dispersion_at_one (upperRoot_solves 1)] using hR.tendsto
  change Tendsto sheetRoot (𝓝 1) (𝓝 (sheetRoot 1))
  rw [sheetRoot_one]; exact diskRoot_tendsto_one.if' hT

theorem sheetRoot_analytic_upper {W : ℂ} (h : 0<W.im) : AnalyticAt ℂ sheetRoot W := by
  apply (diskRoot_analytic_offSegment (Or.inl h.ne')).congr
  filter_upwards [continuousAt_const.eventually_lt continuous_im.continuousAt h] with z hz
  exact (sheetRoot_at_upper hz).symm

theorem sheetRoot_analytic_real {w : ℝ} (hl : -1<w) (hn : w≠1) : AnalyticAt ℂ sheetRoot (w:ℂ) := by
  rcases lt_or_gt_of_ne hn with h|h
  · let ψ := Real.arccos w
    have hp : 0<ψ := Real.arccos_pos.mpr h
    have hπ : ψ<Real.pi := Real.arccos_lt_pi.mpr hl
    have hw : Real.cos ψ=w := Real.cos_arccos hl.le h.le
    rw [←hw]; exact (upperRoot_analyticAt_angle hp hπ).congr (sheetRoot_at_oscillator hp hπ).symm
  · have hs : offSegment (w:ℂ) := Or.inr (by simpa [abs_of_pos (by linarith : 0<w)] using h)
    exact (diskRoot_analytic_offSegment hs).congr (sheetRoot_at_exterior h).symm

theorem sheetRoot_continuous_real {w : ℝ} (hl : -1<w) : ContinuousAt sheetRoot (w:ℂ) := by
  by_cases h : w=1
  · simpa [h] using sheetRoot_continuous_one
  · exact (sheetRoot_analytic_real hl h).continuousAt

theorem real_sheet_root_cases {w : ℝ} (hl : -1<w) :
    (‖sheetRoot (w:ℂ)‖<1) ∨ (w=1 ∧ sheetRoot (w:ℂ)=1) ∨
       ((sheetRoot (w:ℂ)).im<0 ∧ ‖sheetRoot (w:ℂ)‖=1) := by
  rcases lt_trichotomy w 1 with h|h|h
  · let ψ := Real.arccos w
    have hp : 0<ψ := Real.arccos_pos.mpr h
    have hπ : ψ<Real.pi := Real.arccos_lt_pi.mpr hl
    have hw : Real.cos ψ=w := Real.cos_arccos hl.le h.le
    right; right
    rw [←hw,(sheetRoot_at_oscillator hp hπ).self_of_nhds,upperRoot_im_at_angle hp hπ,upperRoot_at_angle_exp hp hπ,norm_exp]
    simpa using neg_neg_of_pos (Real.sin_pos_of_pos_of_lt_pi hp hπ)
  · right; left; subst w; simpa using sheetRoot_one
  · left
    rw [(sheetRoot_at_exterior (W:=(w:ℂ)) h).self_of_nhds]
    exact (diskRoot_spec (Or.inr (by simpa [abs_of_pos (by linarith : 0<w)] using h))).2

theorem boundary_reciprocal_roots {w z : ℝ} (hw : -1<w) (hz : -1<z)
    (hprod : sheetRoot (w:ℂ)*sheetRoot (z:ℂ)=1) : w=1 ∧ z=1 := by
  let u := sheetRoot (w:ℂ)
  let v := sheetRoot (z:ℂ)
  have hu := real_sheet_root_cases hw
  have hv := real_sheet_root_cases hz
  have hnorm {W : ℝ} (hW : -1<W) : ‖sheetRoot (W:ℂ)‖≤1 := by
    rcases real_sheet_root_cases hW with h|h|h
    · exact h.le
    · simp [h.2]
    · exact h.2.le
  have he : ‖u‖*‖v‖=1 := by simpa [u,v] using congrArg norm hprod
  have hu₁ : ‖u‖=1 := le_antisymm (hnorm hw) (by nlinarith [mul_le_mul_of_nonneg_left (hnorm hz) (norm_nonneg u)])
  have hv₁ : ‖v‖=1 := by simpa [hu₁] using he
  have hn : normSq u=1 := by rw [normSq_eq_norm_sq,hu₁]; norm_num
  have hnv : u≠0 := by exact dispersion_ne_zero (sheetRoot_solves _)
  have hconj : v=star u := calc
    v = (u⁻¹*u)*v := by simp [hnv]
    _ = u⁻¹ := by rw [mul_assoc,hprod,mul_one]
    _ = star u := by simp [Complex.inv_def,hn]
  have const_w : w=1 := by
    rcases hu with h|h|h
    · exact (not_lt_of_ge hu₁.ge h).elim
    · exact h.1
    · have him : v.im= -u.im := by rw [hconj]; rfl
      rcases hv with h'|h'|h'
      · exact (not_lt_of_ge hv₁.ge h').elim
      · have heq : v.im=0 := by rw [show v=1 from h'.2]; rfl
        linarith [show u.im<0 from h.1]
      · linarith [show u.im<0 from h.1,show v.im<0 from h'.1]
  have hvEq : v=1 := by simpa [const_w,sheetRoot_one,v] using hprod
  have hs := dispersion_sum (sheetRoot_solves (z:ℂ))
  rw [show sheetRoot (z:ℂ)=1 from hvEq] at hs
  refine ⟨const_w,?_⟩
  have hre := congrArg Complex.re hs
  simpa using (show z=1 by simp at hre; linarith)

theorem physical_angular_reciprocals {x r s : ℝ} (hx : 0<x)
    (h : sheetRoot ((x:ℂ)-cos (r:ℂ))*sheetRoot ((x:ℂ)-cos (s:ℂ))=1) :
    x-Real.cos r=1 ∧ x-Real.cos s=1 := by
  apply boundary_reciprocal_roots (by linarith [Real.cos_le_one r]) (by linarith [Real.cos_le_one s])
  simpa only [ofReal_sub,ofReal_cos] using h

end
end LinIsing.ISO
