import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Integral.CircleAverage

/-! Common one-variable contour deformation for the two manuscript site integrals.
The compact annulus may have poles in its hole. -/
noncomputable section
namespace LinIsing.ManuscriptContours
open Complex Real Set Metric MeasureTheory
open scoped Topology Interval

/-- The zero Laurent coefficient is invariant under expanding a circle
through the indicated annulus. Continuity suffices at the two endpoints. -/
theorem annular_circle_average {r R : ℝ} (hr : 0<r) (hle : r≤R) {f : ℂ→ℂ}
    (hc : ContinuousOn f (closedBall 0 R \ ball 0 r))
    (hd : ∀ z∈ball 0 R \ closedBall 0 r,DifferentiableAt ℂ f z) :
    circleAverage f 0 R=circleAverage f 0 r := by
  rw [circleAverage_eq_circleIntegral (hr.trans_le hle).ne',circleAverage_eq_circleIntegral hr.ne']
  congr 1
  exact circleIntegral_sub_center_inv_smul_eq_of_differentiable_on_annulus_off_countable
    hr hle (s:=∅) countable_empty hc (fun z hz => hd z hz.1)

/-- Haar angle form of the same one-variable deformation on (−π,π]. -/
theorem annular_angle_integral {r R : ℝ} (hr : 0<r) (hle : r≤R) {f : ℂ→ℂ}
    (hc : ContinuousOn f (closedBall 0 R \ ball 0 r))
    (hd : ∀ z∈ball 0 R \ closedBall 0 r,DifferentiableAt ℂ f z) :
    (∫ θ in Ioc (-π) π, f (circleMap 0 R θ))=∫ θ in Ioc (-π) π, f (circleMap 0 r θ) := by
  have angle (ρ : ℝ) : (∫ θ in Ioc (-π) π, f (circleMap 0 ρ θ)) =
      (2*π) • circleAverage f 0 ρ := by
    have hp := ((periodic_circleMap 0 ρ).comp f).intervalIntegral_add_eq (-π) 0
    rw [show -π+2*π=π by ring,zero_add] at hp
    simp only [Function.comp_apply] at hp
    rw [←intervalIntegral.integral_of_le (by linarith [pi_pos] : -π≤π),hp,circleAverage_def,
      smul_smul,mul_inv_cancel₀ two_pi_pos.ne',one_smul]
  rw [angle,angle,annular_circle_average hr hle hc hd]

end LinIsing.ManuscriptContours
