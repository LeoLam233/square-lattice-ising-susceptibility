import IsingCommon.UISDCLocalManuscriptCollision

/-! A single representative of a completed-measurable cutoff serves the
whole parameter family, including its neighborhood and support conditions. -/
noncomputable section
namespace LinIsing.UISDC.LocalPeriod
open Filter Set Metric MeasureTheory
open scoped Topology

theorem cutoff_representative {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} (o : E) {r R M : ℝ} (hrR : r ≤ R) (hM : 1 ≤ M)
    (f : E → ℂ) (hf : AEStronglyMeasurable f μ)
    (bound : ∀ᵐ v ∂μ, ‖f v‖ ≤ M) (inside : ∀ v ∈ ball o r, f v = 1)
    (outside : ∀ v ∉ closedBall o R, f v = 0) :
    ∃ g : E → ℂ, Measurable g ∧ f =ᵐ[μ] g ∧ (∀ v, ‖g v‖ ≤ M) ∧
      (∀ v ∈ ball o r, g v = 1) ∧ (∀ v ∉ closedBall o R, g v = 0) := by
  classical
  let f₀ := hf.mk f
  have hm : Measurable f₀ := hf.stronglyMeasurable_mk.measurable
  let clipped : E → ℂ := fun v => if ‖f₀ v‖ ≤ M then f₀ v else 0
  have hc : Measurable clipped := hm.ite (measurableSet_le hm.norm measurable_const) measurable_const
  let g : E → ℂ := fun v => if v ∈ ball o r then 1 else if v ∈ closedBall o R then clipped v else 0
  have hsub : ball o r ⊆ closedBall o R := (ball_subset_ball hrR).trans ball_subset_closedBall
  refine ⟨g,measurable_const.ite measurableSet_ball (hc.ite measurableSet_closedBall measurable_const),?_,?_,?_,?_⟩
  · filter_upwards [hf.ae_eq_mk,bound] with v hv hb
    change f v = f₀ v at hv
    by_cases hi : v ∈ ball o r
    · simpa only [g,ite_eq_left hi] using inside v hi
    by_cases ho : v ∈ closedBall o R
    · have hb₀ : ‖f₀ v‖ ≤ M := hv ▸ hb
      simpa only [g,ite_eq_right hi,ite_eq_left ho,clipped,ite_eq_left hb₀] using hv
    · simpa only [g,ite_eq_right hi,ite_eq_right ho] using outside v ho
  · intro v
    by_cases hi : v ∈ ball o r
    · simpa only [g,ite_eq_left hi,norm_one] using hM
    by_cases ho : v ∈ closedBall o R
    · by_cases hb : ‖f₀ v‖ ≤ M
      · simpa only [g,ite_eq_right hi,ite_eq_left ho,clipped,ite_eq_left hb] using hb
      · simpa only [g,ite_eq_right hi,ite_eq_left ho,clipped,ite_eq_right hb,norm_zero] using zero_le_one.trans hM
    · simpa only [g,ite_eq_right hi,ite_eq_right ho,norm_zero] using zero_le_one.trans hM
  · exact fun v hi => by simp only [g,ite_eq_left hi]
  · exact fun v ho => by simp only [g,ite_eq_right (fun hi => ho (hsub hi)),ite_eq_right ho]

theorem representative_periods {E T : Type*} [MeasurableSpace E] {μ : Measure E}
    {f g : E → ℂ} (h : f =ᵐ[μ] g) (density : T → E → ℂ) :
    ∀ z, (∫ v, f v * density z v ∂μ) = ∫ v, g v * density z v ∂μ :=
  fun z => integral_congr_ae (h.mul (EventuallyEq.rfl : density z =ᵐ[μ] density z))

end LinIsing.UISDC.LocalPeriod
