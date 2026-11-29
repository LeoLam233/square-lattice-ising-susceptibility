import IsingCommon.UISDCLocalPoleCoefficient

/-! The manuscript's Rouché step for a linear comparator on a genuine
complex circle. The logarithm of f/(a(z−c)) is single-valued on the
circle. Its logarithmic derivative computes the winding count. -/
namespace LinIsing.UISDC.Negative
noncomputable section
open Set Filter Complex Metric
open scoped Topology Interval

theorem linear_rouche {f : ℂ→ℂ} {c a : ℂ} {R : ℝ} (hR : 0<R) (ha : a≠0)
    (hf : AnalyticOnNhd ℂ f (closedBall c R)) (hclose : ∀ z∈sphere c R,‖f z-a*(z-c)‖<‖a*(z-c)‖) :
    (∮ z in C(c,R),deriv f z/f z)=2*(Real.pi:ℂ)*I ∧ ∃ z∈ball c R,f z=0 := by
  let L := fun z : ℂ => a*(z-c)
  let P := fun z : ℂ => log (f z/L z)
  have hzc {z : ℂ} (hz : z∈sphere c R) : z-c≠0 := by
    intro eq
    have h0 := mem_sphere_iff_norm.mp hz
    rw [eq,norm_zero] at h0
    exact hR.ne h0
  have hL {z : ℂ} (hz : z∈sphere c R) : L z≠0 := mul_ne_zero ha (hzc hz)
  have hsl {z : ℂ} (hz : z∈sphere c R) : f z/L z∈slitPlane := by
    have he : f z/L z-1=(f z-L z)/L z := by field_simp [hL hz]
    have h := (div_lt_one (norm_pos_iff.mpr (hL hz))).mpr (hclose z hz)
    rw [←norm_div,←he] at h
    have hr := (Complex.abs_re_le_norm (f z/L z-1)).trans_lt h
    simp only [Complex.sub_re,Complex.one_re] at hr
    exact Or.inl (by linarith only [(abs_lt.mp hr).1])
  have hnon {z : ℂ} (hz : z∈sphere c R) : f z≠0 :=
    fun h => (Complex.slitPlane_ne_zero (hsl hz)) (by rw [h,zero_div])
  have hlog : ∮ z in C(c,R),deriv f z/f z-(z-c)⁻¹=0 := by
    apply circleIntegral.integral_eq_zero_of_hasDerivWithinAt (f:=P) hR.le
    intro z hz
    have hder := (((hf z (sphere_subset_closedBall hz)).differentiableAt.hasDerivAt.div
      (((hasDerivAt_id z).sub_const c).const_mul a) (hL hz)).clog (hsl hz))
    apply (hder.congr_deriv _).hasDerivWithinAt
    simp only [id_eq,Pi.div_apply]
    have hfz := hnon hz
    have hz' := hzc hz
    field_simp [hfz,hz',ha]
  have hI₁ : CircleIntegrable (fun z => deriv f z/f z) c R := by
    apply ContinuousOn.circleIntegrable hR.le
    intro z hz
    exact (((hf z (sphere_subset_closedBall hz)).deriv.continuousAt.div (hf z (sphere_subset_closedBall hz)).continuousAt (hnon hz))).continuousWithinAt
  have hI₂ : CircleIntegrable (fun z => (z-c)⁻¹) c R := by
    apply ContinuousOn.circleIntegrable hR.le
    intro z hz
    exact ((continuousAt_id.sub continuousAt_const).inv₀ (hzc hz)).continuousWithinAt
  rw [circleIntegral.integral_sub hI₁ hI₂,circleIntegral.integral_sub_center_inv c hR.ne',sub_eq_zero] at hlog
  refine ⟨hlog,?_⟩
  by_contra! hn
  have hdisc (z : ℂ) (hz : z∈closedBall c R) : f z≠0 := by
    rcases lt_or_eq_of_le (mem_closedBall.mp hz) with hi|he
    · exact hn z hi
    · exact hnon he
  have hA : AnalyticOnNhd ℂ (fun z => deriv f z/f z) (closedBall c R) :=
    fun z hz => (hf z hz).deriv.div (hf z hz) (hdisc z hz)
  have h0 := (hA.differentiableOn.diffContOnCl_ball subset_rfl).circleIntegral_eq_zero hR.le
  rw [hlog] at h0
  exact Complex.two_pi_I_ne_zero h0

end
end LinIsing.UISDC.Negative
