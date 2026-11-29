import IsingCommon.UISDCLocalRoughDivision
import IsingCommon.UISDCLocalTransferAnalytic

/-! Uniform Cauchy bound for the removable divided difference of H/A on
a shrunk, fixed disk, including its value on the diagonal of the pole. -/
namespace LinIsing.UISDC.Negative
noncomputable section
open Set Filter Complex Metric
open scoped Topology BigOperators

theorem bounded_divided_difference {f : ℂ→ℂ} {R M : ℝ} (hR : 0<R)
    (hf : AnalyticOnNhd ℂ f (closedBall 0 R)) (hm : ∀ z∈closedBall 0 R,‖f z‖≤M)
    {T : ℂ} (hT : T∈ball 0 (R/2)) :
    AnalyticOnNhd ℂ (dslope f T) (ball 0 (R/2)) ∧
      ∀ z∈closedBall 0 (R/2),‖dslope f T z‖≤M/(R/2) := by
  have hsub : closedBall (0:ℂ) (R/2)⊆closedBall 0 R := closedBall_subset_closedBall (half_le_self hR.le)
  have hb (z : ℂ) (hz : z∈closedBall 0 (R/2)) : ‖deriv f z-(0:ℂ)‖≤M/(R/2) := by
    rw [sub_zero]
    exact BoundaryJets.Tails.parameter_disk_deriv_bound hR hf hm hz
  obtain ⟨ha,hq⟩ := divided_derivative_margin (hf.mono hsub) hb hT
  exact ⟨ha,fun z hz => by simpa only [sub_zero] using hq z hz⟩

theorem uniform_quotient_difference {H A : ℂ→ℂ} {R c M : ℝ} (hR : 0<R) (hc : 0<c) (hM : 0≤M)
    (hH : AnalyticOnNhd ℂ H (closedBall 0 R)) (hA : AnalyticOnNhd ℂ A (closedBall 0 R))
    (hH' : ∀ z∈closedBall 0 R,‖H z‖≤M) (hA' : ∀ z∈closedBall 0 R,c≤‖A z‖)
    {T : ℂ} (hT : T∈ball 0 (R/2)) :
    let J := fun z => H z/A z
    AnalyticOnNhd ℂ J (closedBall 0 R) ∧
      AnalyticOnNhd ℂ (dslope J T) (ball 0 (R/2)) ∧ ∀ z∈closedBall 0 (R/2),‖dslope J T z‖≤(M/c)/(R/2) := by
  let J := fun z => H z/A z
  have ha : AnalyticOnNhd ℂ J (closedBall 0 R) := fun z hz => (hH z hz).div (hA z hz) (norm_pos_iff.mp (hc.trans_le (hA' z hz)))
  have hb (z : ℂ) (hz : z∈closedBall 0 R) : ‖J z‖≤M/c := by
    rw [show J z=H z/A z from rfl,norm_div]
    exact div_le_div₀ hM (hH' z hz) hc (hA' z hz)
  exact ⟨ha,bounded_divided_difference hR ha hb hT⟩

end
end LinIsing.UISDC.Negative
