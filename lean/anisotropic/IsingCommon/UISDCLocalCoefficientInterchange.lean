import IsingCommon.UISDCLocalCoefficientParametric

/-! Interchange every fixed coefficient with the original independent-angle
integral. The derivative identity on a smaller disk is obtained by dominated
differentiation; iterating it never assumes regularity of an integrated jet. -/
namespace LinIsing.UISDC.Negative
noncomputable section
open Set Filter Complex Metric MeasureTheory BoundaryJets.Tails
open scoped Topology BigOperators

theorem integral_all_coefficients {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ] (j : ℕ)
    {f : ℂ→X→ℂ} {c : ℂ} {r M : ℝ} (hr : 0<r)
    (hm : ∀ z∈closedBall c r,AEStronglyMeasurable (f z) μ)
    (ha : ∀ x,AnalyticOnNhd ℂ (fun t=>f t x) (closedBall c r))
    (hb : ∀ x,∀ z∈closedBall c r,‖f z x‖≤M) :
    Integrable (fun x=>iteratedDeriv j (fun t=>f t x) c) μ ∧
      iteratedDeriv j (fun t=>∫ x,f t x∂μ) c=∫ x,iteratedDeriv j (fun t=>f t x) c∂μ := by
  induction j generalizing f r M with
  | zero =>
    have H := mem_closedBall_self (x:=c) hr.le
    simp only [iteratedDeriv_zero]
    exact ⟨(integrable_const M).mono' (hm c H) (Eventually.of_forall fun x=>hb x c H),trivial⟩
  | succ j ih =>
    let D := fun t x=>deriv (fun w=>f w x) t
    have hsub : closedBall c (r/2)⊆closedBall c r := closedBall_subset_closedBall (half_le_self hr.le)
    have hd (z : ℂ) (hz : z∈closedBall c (r/2)) : closedBall c r∈𝓝 z :=
      Filter.mem_of_superset (isOpen_ball.mem_nhds (closedBall_subset_ball (half_lt_self hr) hz)) ball_subset_closedBall
    obtain ⟨hi,he⟩ := ih (f:=D) (r:=r/2) (M:=M/(r/2)) (half_pos hr)
      (fun z hz=>aestronglyMeasurable_parameter_deriv (hd z hz) hm (Eventually.of_forall (fun x=>(ha x z (hsub hz)).differentiableAt)))
      (fun x z hz=>(ha x z (hsub hz)).deriv) (fun x z hz=>parameter_disk_deriv_bound hr (ha x) (hb x) hz)
    have H : deriv (fun t=>∫ x,f t x∂μ)=ᶠ[𝓝 c] fun t=>∫ x,D t x∂μ :=
      Filter.eventually_of_mem (ball_mem_nhds c (half_pos hr)) (fun z hz=>(integral_deriv_on_half_disk hr hm ha hb z hz).deriv)
    simp_rw [iteratedDeriv_succ']
    exact ⟨hi,(H.iteratedDeriv_eq j).trans he⟩

end
end LinIsing.UISDC.Negative
