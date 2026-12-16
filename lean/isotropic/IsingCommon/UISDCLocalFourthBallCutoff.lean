import IsingCommon.UISDCLocalFourthDivergence
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! A compact C¹ radial weight on the actual unit ball. Its derivative
vanishes on the boundary, including in directions tangent to the sphere. -/
namespace LinIsing.UISDC.Fourth
noncomputable section
open MeasureTheory Set Metric Filter IsingBulk.AnisoF002.NegativeHT.Angular
open scoped Topology

def positiveSquare (t : ℝ) : ℝ := (max t 0)^2

theorem positiveSquare_hasDerivAt (a : ℝ) : HasDerivAt positiveSquare (2*max a 0) a := by
  rcases lt_trichotomy a 0 with hn|rfl|hp
  · rw [max_eq_right hn.le,mul_zero]
    apply (hasDerivAt_const a (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [eventually_lt_nhds hn] with y hy
    simp [positiveSquare,max_eq_right hy.le]
  · rw [max_self,mul_zero,hasDerivAt_iff_tendsto_slope_zero]
    have he (t : ℝ) : t⁻¹ • (positiveSquare (0+t)-positiveSquare 0)=max t 0 := by
      rcases le_or_gt t 0 with hn|hp
      · simp [positiveSquare,max_eq_right hn]
      · simp [positiveSquare,max_eq_left hp.le,smul_eq_mul,pow_two,hp.ne']
    simp_rw [he]
    simpa using ((continuous_id.max (continuous_const (y:=(0:ℝ)))).continuousAt
      (x:=(0:ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  · rw [max_eq_left hp.le]
    have h : HasDerivAt (fun t : ℝ => t^2) (2*a) a := by simpa using (hasDerivAt_id a).fun_pow 2
    apply h.congr_of_eventuallyEq
    filter_upwards [eventually_gt_nhds hp] with y hy
    simp [positiveSquare,max_eq_left hy.le]

def ballFactor {d : ℕ} (x : constrainedPlane d) : ℝ := max (1-‖x‖^2) 0

def ballCutoff {d : ℕ} (x : constrainedPlane d) : ℝ := positiveSquare (1-‖x‖^2)

@[fun_prop] theorem continuous_ballFactor (d : ℕ) : Continuous (ballFactor (d:=d)) := by
  unfold ballFactor
  fun_prop

@[fun_prop] theorem continuous_ballCutoff (d : ℕ) : Continuous (ballCutoff (d:=d)) :=
  (continuous_ballFactor d).pow 2

theorem ballFactor_zero {d : ℕ} {x : constrainedPlane d} (hx : 1≤‖x‖) : ballFactor x=0 := by
  unfold ballFactor
  apply max_eq_right
  nlinarith [mul_self_le_mul_self (by norm_num : (0:ℝ)≤1) hx]

theorem ballCutoff_zero {d : ℕ} {x : constrainedPlane d} (hx : 1≤‖x‖) : ballCutoff x=0 := by
  change (ballFactor x)^2=0
  simp [ballFactor_zero hx]

theorem ballCutoff_hasFDerivAt {d : ℕ} (x : constrainedPlane d) :
    HasFDerivAt ballCutoff ((-4*ballFactor x) • innerSL ℝ x) x := by
  have h := (positiveSquare_hasDerivAt (1-‖x‖^2)).hasFDerivAt.comp x
    ((hasFDerivAt_const (1:ℝ) x).sub (hasStrictFDerivAt_norm_sq x).hasFDerivAt)
  apply h.congr_fderiv
  ext v
  simp [ballFactor,ContinuousLinearMap.comp_apply,innerSL_apply_apply]
  ring

theorem ballCutoff_fderiv_apply {d : ℕ} (x v : constrainedPlane d) :
    fderiv ℝ ballCutoff x v=(-4*ballFactor x)*inner ℝ x v := by
  rw [(ballCutoff_hasFDerivAt x).fderiv]
  rfl

theorem integrable_unit_support {d : ℕ} {f : constrainedPlane d → ℝ}
    (hf : Continuous f) (hz : ∀ x,1≤‖x‖ → f x=0) : Integrable f (independentMeasure d) := by
  apply hf.integrable_of_hasCompactSupport
  apply (isCompact_closedBall (0:constrainedPlane d) 1).of_isClosed_subset isClosed_closure
  apply closure_minimal _ isClosed_closedBall
  intro x hx
  change ‖x-0‖≤1
  rw [sub_zero]
  by_contra! hn
  exact hx (hz x hn.le)

end
end LinIsing.UISDC.Fourth
