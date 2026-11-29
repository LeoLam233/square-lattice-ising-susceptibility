import IsingCommon.UISDCLocalTransferAnalytic


/-! Interchange every fixed coefficient with the original independent-angle
integral. The derivative identity on a smaller disk is obtained by dominated
differentiation; iterating it never assumes regularity of an integrated jet. -/
namespace LinIsing.UISDC.Negative
noncomputable section
open Set Filter Complex Metric MeasureTheory BoundaryJets.Tails
open scoped Topology BigOperators

theorem integral_deriv_on_half_disk {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {f : ℂ→X→ℂ} {c : ℂ} {r M : ℝ} (hr : 0<r)
    (hm : ∀ z∈closedBall c r,AEStronglyMeasurable (f z) μ)
    (ha : ∀ x,AnalyticOnNhd ℂ (fun t=>f t x) (closedBall c r))
    (hb : ∀ x,∀ z∈closedBall c r,‖f z x‖≤M) :
    ∀ z∈ball c (r/2),HasDerivAt (fun t=>∫ x,f t x∂μ) (∫ x,deriv (fun t=>f t x) z∂μ) z := by
  intro z hz
  have hsub : closedBall c (r/2)⊆closedBall c r := closedBall_subset_closedBall (half_le_self hr.le)
  have H := hsub (ball_subset_closedBall hz)
  have hnb : closedBall c r∈𝓝 z := Filter.mem_of_superset (isOpen_ball.mem_nhds hz) (fun t ht=>hsub (ball_subset_closedBall ht))
  have hi : Integrable (f z) μ := (integrable_const M).mono' (hm z H) (Eventually.of_forall (fun x=>hb x z H))
  have hdm := aestronglyMeasurable_parameter_deriv hnb hm (Eventually.of_forall (fun x=>(ha x z H).differentiableAt))
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=f) (F':=fun t x=>deriv (fun w=>f w x) t)
    (bound:=fun _ : X=>M/(r/2)) (isOpen_ball.mem_nhds hz) (Filter.eventually_of_mem hnb (fun t ht=>hm t ht)) hi hdm
    (Eventually.of_forall (fun x t ht=>parameter_disk_deriv_bound hr (ha x) (hb x) (ball_subset_closedBall ht)))
    (integrable_const _) (Eventually.of_forall (fun x t ht=>(ha x t (hsub (ball_subset_closedBall ht))).differentiableAt.hasDerivAt))).2

end
end LinIsing.UISDC.Negative
