import IsingCommon.UISDCFarTwoIntegral

/-! The original complex far-field estimates for the actual complete coefficients. -/
namespace LinIsing.UISDC.EqualRatio
noncomputable section
open Set Filter Asymptotics MeasureTheory Complex Targets
open scoped Topology BigOperators
set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false

theorem sin_sq_full_circle_complex :
    (∫ q : ℝ in -Real.pi..Real.pi, (Real.sin q : ℂ) ^ 2) = (Real.pi : ℂ) := by
  have he : (fun q : ℝ => (Real.sin q : ℂ) ^ 2) =
      (fun q : ℝ => ((Real.sin q ^ 2 : ℝ) : ℂ)) := by ext q; push_cast; rfl
  rw [he, intervalIntegral.integral_ofReal, integral_sin_sq]
  simp [Real.sin_pi]

theorem sin_sq_cos_full_circle_complex :
    (∫ q : ℝ in -Real.pi..Real.pi, (Real.sin q : ℂ) ^ 2 * (Real.cos q : ℂ)) = 0 := by
  have he : (fun q : ℝ => (Real.sin q : ℂ) ^ 2 * (Real.cos q : ℂ)) =
      (fun q : ℝ => ((Real.sin q ^ 2 * Real.cos q : ℝ) : ℂ)) := by ext q; push_cast; rfl
  rw [he, intervalIntegral.integral_ofReal, integral_sin_sq_mul_cos]
  simp [Real.sin_pi]

theorem isotropic_two_particle_remainder_identity {ζ : ℂ} (hζ : 1 < ‖ζ‖) :
    isoCoefficient 2 ζ - (ζ⁻¹) ^ 4 / 4 =
      (ζ⁻¹) ^ 4 / (4 * (Real.pi : ℂ)) *
        ∫ q : ℝ in -Real.pi..Real.pi, (Real.sin q : ℂ) ^ 2 *
          (twoParticleFactor ζ q - 1 - 4 * (Real.cos q : ℂ) / ζ) := by
  have hz : ζ ≠ 0 := norm_ne_zero_iff.mp (by linarith : ‖ζ‖ ≠ 0)
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hs : Continuous (fun q : ℝ => (Real.sin q : ℂ) ^ 2) :=
    (Complex.continuous_ofReal.comp Real.continuous_sin).pow 2
  have hc : Continuous (fun q : ℝ => (Real.cos q : ℂ)) :=
    Complex.continuous_ofReal.comp Real.continuous_cos
  have hm : IntervalIntegrable (fun q : ℝ =>
      (Real.sin q : ℂ) ^ 2 * twoParticleFactor ζ q) volume (-Real.pi) Real.pi :=
    (hs.mul (twoParticleFactor_continuous hζ)).intervalIntegrable _ _
  have hsi := hs.intervalIntegrable (μ := volume) (-Real.pi) Real.pi
  have hci : IntervalIntegrable (fun q : ℝ => (4 / ζ) *
      ((Real.sin q : ℂ) ^ 2 * (Real.cos q : ℂ))) volume (-Real.pi) Real.pi :=
    (continuous_const.mul (hs.mul hc)).intervalIntegrable _ _
  have hI : (∫ q : ℝ in -Real.pi..Real.pi, (Real.sin q : ℂ) ^ 2 *
      (twoParticleFactor ζ q - 1 - 4 * (Real.cos q : ℂ) / ζ)) =
      (∫ q : ℝ in -Real.pi..Real.pi, (Real.sin q : ℂ) ^ 2 * twoParticleFactor ζ q) -
        (Real.pi : ℂ) := by
    calc
      _ = ∫ q : ℝ in -Real.pi..Real.pi,
          ((Real.sin q : ℂ) ^ 2 * twoParticleFactor ζ q - (Real.sin q : ℂ) ^ 2) -
            (4 / ζ) * ((Real.sin q : ℂ) ^ 2 * (Real.cos q : ℂ)) := by
        congr 1
        ext q
        ring
      _ = _ := by
        rw [intervalIntegral.integral_sub (hm.sub hsi) hci,
          intervalIntegral.integral_sub hm hsi, intervalIntegral.integral_const_mul,
          sin_sq_full_circle_complex, sin_sq_cos_full_circle_complex]
        ring
  rw [hI, far_two_integral hζ]
  field_simp

theorem isotropic_two_particle_sixth_bound {ζ : ℂ} (hζ : 8 < ‖ζ‖) :
    ‖isoCoefficient 2 ζ - (ζ⁻¹) ^ 4 / 4‖ ≤
      (2 : ℝ) ^ 20 / ‖ζ‖ ^ 6 := by
  have hR : 0 < ‖ζ‖ := by linarith
  have hpoint (q : ℝ) : ‖(Real.sin q : ℂ) ^ 2 *
      (twoParticleFactor ζ q - 1 - 4 * (Real.cos q : ℂ) / ζ)‖ ≤
      (2 : ℝ) ^ 21 / ‖ζ‖ ^ 2 := by
    have hs : ‖(Real.sin q : ℂ)‖ ≤ 1 := by
      simpa only [Complex.norm_real, Real.norm_eq_abs] using Real.abs_sin_le_one q
    rw [norm_mul, norm_pow]
    exact (mul_le_mul (pow_le_one₀ (norm_nonneg _) hs)
      (twoParticleFactor_second_error hζ q) (norm_nonneg _) (by norm_num)).trans_eq (one_mul _)
  have hI := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := -Real.pi) (b := Real.pi) (fun q _ => hpoint q)
  rw [show Real.pi - -Real.pi=2*Real.pi by ring] at hI
  simp only [abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi)] at hI
  rw [isotropic_two_particle_remainder_identity (by linarith : 1 < ‖ζ‖), norm_mul]
  have hpi : ‖4 * (Real.pi : ℂ)‖ = 4 * Real.pi := by
    rw [norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos]
  rw [norm_div, norm_pow, norm_inv, hpi]
  calc
    _ ≤ (‖ζ‖⁻¹ ^ 4 / (4 * Real.pi)) *
        (((2 : ℝ) ^ 21 / ‖ζ‖ ^ 2) * (2 * Real.pi)) :=
      mul_le_mul_of_nonneg_left hI (by positivity)
    _ = _ := by field_simp; ring

theorem isotropic_two_particle_sixth_order :
    (fun ζ : ℂ => isoCoefficient 2 ζ - (ζ⁻¹) ^ 4 / 4)
      =O[cocompact ℂ] (fun ζ : ℂ => (ζ⁻¹) ^ 6) := by
  apply IsBigO.of_bound ((2 : ℝ) ^ 20)
  filter_upwards [tendsto_norm_cocompact_atTop (eventually_gt_atTop (8 : ℝ))] with ζ hζ
  simpa only [norm_pow, norm_inv, div_eq_mul_inv, inv_pow] using
    isotropic_two_particle_sixth_bound hζ

theorem isotropic_inv_pow_isBigO {n m : ℕ} (hnm : n ≤ m) :
    (fun ζ : ℂ => (ζ⁻¹) ^ m) =O[cocompact ℂ] (fun ζ : ℂ => (ζ⁻¹) ^ n) := by
  apply IsBigO.of_bound 1
  filter_upwards [tendsto_norm_cocompact_atTop (eventually_gt_atTop (1 : ℝ))] with ζ hζ
  rw [one_mul, norm_pow, norm_pow, norm_inv]
  exact pow_le_pow_of_le_one (inv_nonneg.mpr (norm_nonneg ζ))
    (inv_le_one_of_one_le₀ hζ.le) hnm

theorem isotropic_far_tail_isBigO {m : ℕ} (hm : 1 ≤ m) :
    (fun ζ : ℂ => ∑' n : ℕ, isoCoefficient (2 * n + m) ζ)
      =O[cocompact ℂ] (fun ζ : ℂ => (ζ⁻¹) ^ (m ^ 2)) := by
  apply IsBigO.of_bound (2 * (32 : ℝ) ^ (m ^ 2))
  filter_upwards [tendsto_norm_cocompact_atTop (eventually_gt_atTop (64 : ℝ))] with ζ hζ
  convert isotropic_far_tail_bound hζ hm using 1
  rw [norm_pow, norm_inv, div_pow]
  ring

theorem isotropic_low_prefactor_bounded :
    (fun ζ : ℂ => (1 - (ζ⁻¹) ^ 4) ^ (1 / 4 : ℂ))
      =O[cocompact ℂ] (fun _ : ℂ => (1 : ℂ)) := by
  apply IsBigO.of_bound 2
  filter_upwards [tendsto_norm_cocompact_atTop (eventually_gt_atTop (1 : ℝ))] with ζ hζ
  simpa only [norm_one, mul_one] using isotropic_high_fourth_root_bound
    (s := ζ⁻¹) (by rw [norm_inv]; exact inv_le_one_of_one_le₀ hζ.le)

theorem isotropic_low_prefactor_remainder :
    (fun ζ : ℂ => (1 - (ζ⁻¹) ^ 4) ^ (1 / 4 : ℂ) - 1)
      =O[cocompact ℂ] (fun ζ : ℂ => (ζ⁻¹) ^ 4) := by
  have hf : DifferentiableAt ℂ (fun w : ℂ => (1 - w) ^ (1 / 4 : ℂ)) 0 := by
    apply DifferentiableAt.cpow
    · fun_prop
    · fun_prop
    · simp
  have hbase : (fun w : ℂ => (1 - w) ^ (1 / 4 : ℂ) - 1)
      =O[𝓝 0] (fun w : ℂ => w) := by simpa using hf.isBigO_sub
  have hi : Tendsto (fun ζ : ℂ => ζ⁻¹) (cocompact ℂ) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    convert (tendsto_norm_cocompact_atTop (E := ℂ)).inv_tendsto_atTop using 1
    ext ζ
    exact norm_inv ζ
  have hi4 : Tendsto (fun ζ : ℂ => (ζ⁻¹) ^ 4) (cocompact ℂ) (𝓝 0) := by
    simpa using hi.pow 4
  exact hbase.comp_tendsto hi4

theorem isotropic_low_tail_identity {ζ : ℂ} (hζ : 64 < ‖ζ‖) :
    isoReduced .low ζ =
      (1 - (ζ⁻¹) ^ 4) ^ (1 / 4 : ℂ) *
        (isoCoefficient 2 ζ +
          ∑' n : ℕ, isoCoefficient (2 * n + 4) ζ) := by
  have hs := (isotropic_far_tail_summable hζ (m := 2) (by omega)).of_norm
  rw [isoReduced,hs.tsum_eq_zero_add,inv_pow]
  simp only [Nat.mul_zero, zero_add]
  congr 2

theorem isotropic_low_sixth_order :
    (fun ζ : ℂ => isoReduced .low ζ - 1 / (4 * ζ ^ 4))
      =O[cocompact ℂ] (fun ζ : ℂ => (ζ⁻¹) ^ 6) := by
  let P : ℂ → ℂ := fun ζ => (1 - (ζ⁻¹) ^ 4) ^ (1 / 4 : ℂ)
  let T : ℂ → ℂ := fun ζ => ∑' n : ℕ, isoCoefficient (2 * n + 4) ζ
  have hp : P =O[cocompact ℂ] (fun _ : ℂ => (1 : ℂ)) := isotropic_low_prefactor_bounded
  have hfirst : (fun ζ => P ζ * (isoCoefficient 2 ζ - (ζ⁻¹) ^ 4 / 4))
      =O[cocompact ℂ] (fun ζ : ℂ => (ζ⁻¹) ^ 6) := by
    simpa only [one_mul] using hp.mul isotropic_two_particle_sixth_order
  have hsecond8 : (fun ζ => (P ζ - 1) * ((ζ⁻¹) ^ 4 / 4))
      =O[cocompact ℂ] (fun ζ : ℂ => (ζ⁻¹) ^ 8) := by
    have hh := (isotropic_low_prefactor_remainder.mul
      (isBigO_refl (fun ζ : ℂ => (ζ⁻¹) ^ 4) (cocompact ℂ))).const_mul_left (1 / 4 : ℂ)
    apply hh.congr
    · intro ζ
      dsimp [P]
      ring
    · intro ζ
      rw [← pow_add]
  have hsecond := hsecond8.trans (isotropic_inv_pow_isBigO (n := 6) (by omega))
  have htail16 : T =O[cocompact ℂ] (fun ζ : ℂ => (ζ⁻¹) ^ 16) := by
    simpa only [Nat.reducePow] using isotropic_far_tail_isBigO (m := 4) (by omega)
  have hthird : (fun ζ => P ζ * T ζ) =O[cocompact ℂ] (fun ζ : ℂ => (ζ⁻¹) ^ 6) := by
    have hh : (fun ζ => P ζ * T ζ) =O[cocompact ℂ] (fun ζ : ℂ => (ζ⁻¹) ^ 16) := by
      simpa only [one_mul] using hp.mul htail16
    exact hh.trans (isotropic_inv_pow_isBigO (by omega))
  refine ((hfirst.add hsecond).add hthird).congr' ?_ Filter.EventuallyEq.rfl
  filter_upwards [tendsto_norm_cocompact_atTop (eventually_gt_atTop (64 : ℝ))] with ζ hζ
  rw [isotropic_low_tail_identity hζ]
  dsimp [P, T]
  simp only [div_eq_mul_inv, mul_inv_rev, ← inv_pow]
  ring

end
end LinIsing.UISDC.EqualRatio
