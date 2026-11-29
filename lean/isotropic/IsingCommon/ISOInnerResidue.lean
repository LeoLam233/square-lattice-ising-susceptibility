import IsingCommon.ISOSlitRoot
import Mathlib.Analysis.Complex.CauchyIntegral

/-! ISO 188–198: residue of the real-energy double-circle integrand in
one inner variable, including its logarithmic measure dv/v, its lattice
power, the actual two roots, and the physical one-body normalization. -/
namespace LinIsing.ISO

noncomputable section
open Complex Set Metric
open scoped Topology BigOperators

def reciprocalEnergy (W v : ℂ) : ℂ := W-(v+v⁻¹)/2

theorem inner_quadratic_factor {W u : ℂ} (hs : solvesDispersion W u) {v : ℂ} (hv : v≠0) :
    v*reciprocalEnergy W v=-(v-u)*(v-u⁻¹)/2 := by
  have hu := dispersion_ne_zero hs
  have ht := dispersion_sum hs
  unfold reciprocalEnergy
  rw [show W=(u+u⁻¹)/2 by rw [ht]; ring]
  field_simp [hu,hv]
  ring

theorem inner_physical_residue {W u : ℂ} (hs : solvesDispersion W u) {ρ : ℝ}
    (huρ : ‖u‖ < ρ) (hρ : ρ≤1) (A : ℕ) (G : ℂ → ℂ) (hG : AnalyticOnNhd ℂ G (closedBall 0 ρ)) :
    (2*(Real.pi:ℂ)*I)⁻¹ * (∮ v in C(0,ρ), v^A*G v/(v*reciprocalEnergy W v)) =
      u^A*G u*oneBody u := by
  have hu := dispersion_ne_zero hs
  have hρp : 0<ρ := (norm_nonneg _).trans_lt huρ
  have hu1 := huρ.trans_le hρ
  have houter : 1<‖u⁻¹‖ := by rw [norm_inv]; exact (one_lt_inv₀ (norm_pos_iff.mpr hu)).mpr hu1
  have haway {v : ℂ} (hv : v∈closedBall (0:ℂ) ρ) : v-u⁻¹≠0 := by
    intro h
    have hh : ‖v‖≤ρ := by simpa using hv
    rw [sub_eq_zero.mp h] at hh
    linarith
  let F := fun v : ℂ => -2*(v^A*G v)/(v-u⁻¹)
  have ha : AnalyticOnNhd ℂ F (closedBall 0 ρ) := by
    intro v hv
    exact (analyticAt_const.mul ((analyticAt_id.pow A).mul (hG v hv))).div (analyticAt_id.sub analyticAt_const) (haway hv)
  have hin : u∈ball (0:ℂ) ρ := by simpa using huρ
  have heq : EqOn (fun v : ℂ => v^A*G v/(v*reciprocalEnergy W v)) (fun v => (v-u)⁻¹ • F v) (sphere 0 ρ) := by
    intro v hv
    have hnorm : ‖v‖=ρ := by simpa using hv
    have hvn : v≠0 := norm_pos_iff.mp (hnorm ▸ hρp)
    have hne : v-u≠0 := fun h => by rw [sub_eq_zero.mp h] at hnorm; linarith
    have hne' := haway (sphere_subset_closedBall hv)
    change v^A*G v/(v*reciprocalEnergy W v)=(v-u)⁻¹*F v
    rw [inner_quadratic_factor hs hvn]
    dsimp [F]
    field_simp [hne,hne']
  have hc := Complex.circleIntegral_sub_inv_smul_of_differentiable_on_off_countable (s:=∅) countable_empty hin
    ha.continuousOn (fun v hv => (ha v (ball_subset_closedBall hv.1)).differentiableAt)
  rw [circleIntegral.integral_congr hρp.le heq,hc,smul_eq_mul,←mul_assoc,inv_mul_cancel₀ (by simp [Real.pi_ne_zero]),one_mul]
  have h1 : 1-u^2≠0 := by rw [pow_two]; exact reciprocal_gap_in_disk hu1 hu1
  have h2 := haway (ball_subset_closedBall hin)
  have hsc : (-2:ℂ)/(u-u⁻¹)=2*u/(1-u^2) := by
    apply (div_eq_div_iff h2 h1).mpr
    field_simp [hu]
    ring
  calc
    F u=u^A*G u*((-2)/(u-u⁻¹)) := by dsimp [F]; ring
    _ = _ := by rw [hsc]; rfl

theorem spectator_pair_analytic {a : ℂ} {ρ : ℝ} (hρ : ρ≤1) (ha : ‖a‖<1) :
    AnalyticOnNhd ℂ (fun v => pairH a v) (closedBall 0 ρ) ∧
    AnalyticOnNhd ℂ (fun v => pairH v a) (closedBall 0 ρ) := by
  have hgap (v : ℂ) (hv : v∈closedBall (0:ℂ) ρ) : 1-a*v≠0 := by
    have hv' : ‖v‖≤1 := (by simpa using hv : ‖v‖≤ρ).trans hρ
    have hprod : ‖a*v‖<1 := by
      rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) hv').trans_lt ha
    intro hz
    rw [←sub_eq_zero.mp hz,norm_one] at hprod
    exact lt_irrefl _ hprod
  constructor
  · exact fun v hv => (analyticAt_const.sub analyticAt_id).div (analyticAt_const.sub (analyticAt_const.mul analyticAt_id)) (hgap v hv)
  · exact fun v hv => (analyticAt_id.sub analyticAt_const).div (analyticAt_const.sub (analyticAt_id.mul analyticAt_const)) (by simpa [mul_comm] using hgap v hv)

end
end LinIsing.ISO
