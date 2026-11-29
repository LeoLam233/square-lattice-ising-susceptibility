import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.Analysis.SpecialFunctions.Integrals.PosLogEqCircleAverage

/-! Logarithmic circle averages in the manuscript deletion argument,
with possible coincidences on the integrating circle included. -/
noncomputable section
namespace LinIsing.UISDC.CircleLogs
open Set Metric Real MeasureTheory
open scoped Topology

/-- The exact mean of a deleted numerator, for every center and every
location of the other coordinate, even at tangency. -/
theorem numerator_mean (center neighbor : ℂ) {r : ℝ} (hr : 0<r) :
    circleAverage (fun z => Real.log ‖z-neighbor‖) center r=
      Real.log (max r ‖center-neighbor‖) := by
  rw [circleAverage_log_norm_sub_const_eq_log_radius_add_posLog hr.ne']
  rw [Real.posLog_eq_log_max_one (mul_nonneg (inv_nonneg.mpr hr.le) (norm_nonneg _))]
  rw [←Real.log_mul hr.ne' (ne_of_gt (zero_lt_one.trans_le (le_max_left _ _))),
    mul_max_of_nonneg _ _ hr.le,mul_one,←mul_assoc,mul_inv_cancel₀ hr.ne',one_mul]

theorem deleted_numerator_lower (center neighbor : ℂ) {r : ℝ} (hr : 0<r) :
    Real.log r≤circleAverage (fun z => Real.log ‖z-neighbor‖) center r := by
  rw [numerator_mean center neighbor hr]
  exact Real.log_le_log hr (le_max_left _ _)

theorem denominator_mean (center neighbor : ℂ) {r : ℝ} (hr : 0<r)
    (hg : ∀ z∈closedBall center r, 1-z*neighbor≠0) :
    circleAverage (fun z => Real.log ‖1-z*neighbor‖) center r=Real.log ‖1-center*neighbor‖ := by
  apply AnalyticOnNhd.circleAverage_log_norm_of_ne_zero
  · intro z _
    exact analyticAt_const.sub (analyticAt_id.mul (analyticAt_const (v:=neighbor)))
  · simpa only [abs_of_pos hr] using hg

/-- The one-variable logarithmic submean inequality, with no zero at the
center; zeros on the circle are allowed. -/
theorem analytic_log_submean {f : ℂ → ℂ} {center : ℂ} {r : ℝ} (hr : 0<r)
    (hf : AnalyticOnNhd ℂ f (closedBall center r)) (hn : f center≠0) :
    Real.log ‖f center‖≤circleAverage (fun z => Real.log ‖f z‖) center r := by
  have hh : AnalyticOnNhd ℂ f (closedBall center |r|) := by simpa only [abs_of_pos hr] using hf
  rw [hh.circleAverage_log_norm hr.ne' hn]
  apply le_add_of_nonneg_left
  apply finsum_nonneg
  intro u
  by_cases hu : u∈closedBall center |r|
  · by_cases hcu : center=u
    · subst u
      simp
    have hdist : 0<‖center-u‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hcu)
    have hdr : ‖center-u‖≤r := by simpa only [mem_closedBall,dist_eq_norm',abs_of_pos hr] using hu
    have hlog : 0≤Real.log (r*‖center-u‖⁻¹) := by
      apply Real.log_nonneg
      rwa [←div_eq_mul_inv,one_le_div hdist]
    exact mul_nonneg (by exact_mod_cast (MeromorphicOn.AnalyticOnNhd.divisor_nonneg hh u)) hlog
  · have h0 := (MeromorphicOn.divisor f (closedBall center |r|)).apply_eq_zero_of_notMem hu
    simp [h0]

end LinIsing.UISDC.CircleLogs
