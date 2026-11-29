import IsingCommon.UISDCFarHighSeries
import IsingCommon.ISOUpperChartGraph
import IsingCommon.UISDCLocalTransferSeries

/-! UISDC 1154–1167. At reciprocal infinity the actual constrained angular
coefficients of positive order have removable zeros. The rank-uniform bound
on one disk controls every derivative of either complete parity series. -/
namespace LinIsing.UISDC.EqualRatio
noncomputable section
open Set Filter Metric Complex Targets BoundaryJets.Tails
open scoped Topology BigOperators

/-- The removable value at the origin in the coordinate `w = ζ⁻¹`. -/
def reciprocalCoefficient (N : ℕ) (w : ℂ) : ℂ :=
  if w = 0 then 0 else isoCoefficient N w⁻¹

theorem reciprocal_coefficient_bound (N : ℕ) {w : ℂ} (hw : ‖w‖ ≤ 1/64) :
    ‖reciprocalCoefficient N w‖ ≤ (32 * ‖w‖) ^ (N ^ 2) / (N.factorial : ℝ) := by
  by_cases hz : w = 0
  · rw [reciprocalCoefficient, ite_eq_left hz, norm_zero]
    positivity
  have hfar : 8 < ‖w⁻¹‖ := by
    rw [norm_inv, ← one_div]
    apply (lt_div_iff₀ (norm_pos_iff.mpr hz)).mpr
    linarith
  rw [reciprocalCoefficient, ite_eq_right hz]
  simpa only [norm_inv, div_inv_eq_mul] using isotropic_coefficient_far_bound hfar N

theorem reciprocal_coefficient_analytic_off_zero {N : ℕ} (hN : 0 < N) {w : ℂ}
    (hz : w ≠ 0) (hw : ‖w‖ < 1) : AnalyticAt ℂ (reciprocalCoefficient N) w := by
  have hE := ISO.physical_particle_slit_analytic hN .plus _ (ISO.energy_mem_slit hz hw.ne)
  have hg : AnalyticAt ℂ ISO.energy w := analyticAt_id.add (analyticAt_id.inv hz)
  apply (hE.comp (f := ISO.energy) hg).congr
  filter_upwards [eventually_ne_nhds hz, (isOpen_lt continuous_norm continuous_const).mem_nhds hw] with u hu hnorm
  have huinv : 1 < ‖u⁻¹‖ := by
    rw [norm_inv, ← one_div]
    exact (lt_div_iff₀ (norm_pos_iff.mpr hu)).mpr (by simpa using hnorm)
  simp only [Function.comp_apply, reciprocalCoefficient, ite_eq_right hu,
    manuscript_coefficient (inv_ne_zero hu) huinv.ne', inv_inv, ISO.energy]
  rw [add_comm]

theorem reciprocal_coefficient_analytic {N : ℕ} (hN : 0 < N) {w : ℂ}
    (hw : ‖w‖ < 1) : AnalyticAt ℂ (reciprocalCoefficient N) w := by
  by_cases hz : w = 0
  · subst w
    have hb : ∀ᶠ z : ℂ in 𝓝 (0 : ℂ), ‖z‖ < 1/64 :=
      (isOpen_lt continuous_norm continuous_const).mem_nhds (by norm_num)
    apply Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
    · filter_upwards [hb.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin (s := {0}ᶜ)] with z hsz hnz
      exact (reciprocal_coefficient_analytic_off_zero hN hnz (by linarith)).differentiableAt
    · rw [ContinuousAt, show reciprocalCoefficient N 0 = 0 by simp [reciprocalCoefficient],
          tendsto_zero_iff_norm_tendsto_zero]
      apply squeeze_zero' (g := fun z : ℂ => (32 * ‖z‖)^(N^2) / (N.factorial : ℝ))
        (Eventually.of_forall fun _ => norm_nonneg _)
      · exact hb.mono fun z h => reciprocal_coefficient_bound N h.le
      · have H : ContinuousAt (fun z : ℂ => (32 * ‖z‖)^(N^2) / (N.factorial : ℝ)) 0 := by fun_prop
        simpa [hN.ne'] using H.tendsto
  · exact reciprocal_coefficient_analytic_off_zero hN hz hw

/-- Any positive parity start has an explicit common geometric majorant on the
closed reciprocal disk; this includes both first physical ranks one and two. -/
theorem reciprocal_parity_majorant {m : ℕ} (hm : 0 < m) (k : ℕ) {w : ℂ}
    (hw : w ∈ closedBall (0 : ℂ) (1/128)) :
    ‖reciprocalCoefficient (2*k+m) w‖ ≤ (1/2 : ℝ)^k := by
  have hnorm : ‖w‖ ≤ 1/128 := by simpa only [mem_closedBall,dist_zero_right] using hw
  by_cases hz : w = 0
  · simp [reciprocalCoefficient, hz]
  have hfar : 64 < ‖w⁻¹‖ := by
    rw [norm_inv, ← one_div]
    apply (lt_div_iff₀ (norm_pos_iff.mpr hz)).mpr
    linarith
  have bound := isotropic_far_tail_term hfar hm k
  rw [norm_inv, div_inv_eq_mul] at bound
  rw [reciprocalCoefficient, ite_eq_right hz]
  exact bound.trans (mul_le_of_le_one_left (by positivity)
    (pow_le_one₀ (by positivity) (by linarith)))

theorem reciprocal_parity_normal_taylor {m : ℕ} (hm : 0 < m) (j : ℕ) :
    ∃ M : ℕ → ℝ, Summable M ∧
      (∀ k, ∀ w ∈ closedBall (0 : ℂ) (1/256),
        ‖iteratedDeriv j (reciprocalCoefficient (2*k+m)) w‖ ≤ M k) ∧
      ∀ w ∈ ball (0 : ℂ) (1/256), HasSum
        (fun k => iteratedDeriv j (reciprocalCoefficient (2*k+m)) w / (j.factorial : ℂ))
        (iteratedDeriv j (fun z => ∑' k, reciprocalCoefficient (2*k+m) z) w / (j.factorial : ℂ)) := by
  let r : ℝ := 1/128
  have hr : 0 < r := by norm_num [r]
  have hhalf : r/2 = 1/256 := by norm_num [r]
  let f := fun k => reciprocalCoefficient (2*k+m)
  have ha (k : ℕ) : AnalyticOnNhd ℂ (f k) (closedBall (0 : ℂ) r) := by
    intro w hw
    apply reciprocal_coefficient_analytic (by omega)
    have H := mem_closedBall.mp hw
    rw [dist_zero_right] at H
    exact H.trans_lt (by norm_num [r])
  have hb (k : ℕ) (w : ℂ) (hw : w ∈ closedBall (0 : ℂ) r) : ‖f k w‖ ≤ (1/2 : ℝ)^k :=
    reciprocal_parity_majorant hm k hw
  let M := fun k => (j.factorial : ℝ) * (1/2 : ℝ)^k / (r/2)^j
  have hM : Summable M := by
    convert summable_geometric_two.mul_left ((j.factorial : ℝ) / (r/2)^j) using 1
    funext k
    dsimp [M]
    ring
  have hbound (k : ℕ) (w : ℂ) (hw : w ∈ closedBall (0 : ℂ) (1/256)) :
      ‖iteratedDeriv j (f k) w‖ ≤ M k :=
    uniform_disk_jet_bound hr (ha k) (hb k) (hhalf ▸ hw) j
  refine ⟨M, hM, hbound, ?_⟩
  intro w hw
  have hs : Summable (fun k => iteratedDeriv j (f k) w) :=
    Summable.of_norm_bounded hM (fun k => hbound k w (ball_subset_closedBall hw))
  have eqj := uniform_disk_iteratedDeriv_tsum hr summable_geometric_two ha hb (hhalf ▸ hw) j
  rw [eqj]
  exact hs.hasSum.div_const _

end
end LinIsing.UISDC.EqualRatio
