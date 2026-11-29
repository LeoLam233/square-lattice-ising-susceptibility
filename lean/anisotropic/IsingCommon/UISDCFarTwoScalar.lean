import IsingCommon.UISDCFarHighSeries

/-! The original complex far-field estimates for the actual complete coefficients. -/
namespace LinIsing.UISDC.EqualRatio
noncomputable section
open Set Filter Asymptotics MeasureTheory Complex Targets
open scoped Topology BigOperators
set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false

def scaledIsotropicRoot (ζ : ℂ) (q : ℝ) : ℂ :=
  ζ * ISO.angleRoot (ISO.energy ζ) q

theorem scaledIsotropicRoot_norm_le {ζ : ℂ} (hζ : 8 < ‖ζ‖) (q : ℝ) :
    ‖scaledIsotropicRoot ζ q‖ ≤ 2 := by
  have hR : 0 < ‖ζ‖ := by linarith
  rw [scaledIsotropicRoot, norm_mul]
  have hh := mul_le_mul_of_nonneg_left (isotropic_root_far_bound hζ q) (norm_nonneg ζ)
  exact hh.trans_eq (by field_simp)

theorem isotropic_root_far_quadratic {ζ : ℂ} (hζ : 8<‖ζ‖) (q : ℝ) :
    let u:=ISO.angleRoot (ISO.energy ζ) q
    u^2-2*(ζ+ζ⁻¹-(Real.cos q:ℂ))*u+1=0 := by
  have nz:=norm_pos_iff.mp (by linarith : 0<‖ζ‖)
  have h:=ISO.diskRoot_spec (ISO.energy_angle_offSegment (ISO.energy_mem_slit nz (by linarith)) q)
  simpa only [ISO.angleRoot,ISO.energy,←Complex.ofReal_cos,ISO.solvesDispersion] using h.1

theorem scaledIsotropicRoot_first_identity {ζ : ℂ} (hζ : 8 < ‖ζ‖) (q : ℝ) :
    scaledIsotropicRoot ζ q - (1 / 2 : ℂ) =
      (Real.cos q : ℂ) * ISO.angleRoot (ISO.energy ζ) q -
        ζ⁻¹ * ISO.angleRoot (ISO.energy ζ) q +
        (ISO.angleRoot (ISO.energy ζ) q) ^ 2 / 2 := by
  unfold scaledIsotropicRoot
  linear_combination (-1 / 2 : ℂ) * isotropic_root_far_quadratic hζ q

theorem scaledIsotropicRoot_first_error {ζ : ℂ} (hζ : 8 < ‖ζ‖) (q : ℝ) :
    ‖scaledIsotropicRoot ζ q - (1 / 2 : ℂ)‖ ≤ 3 / ‖ζ‖ := by
  let u := ISO.angleRoot (ISO.energy ζ) q
  have hR : 0 < ‖ζ‖ := by linarith
  have hu : ‖u‖ ≤ 2 / ‖ζ‖ := isotropic_root_far_bound hζ q
  have hc : ‖(Real.cos q : ℂ)‖ ≤ 1 := by
    simpa only [Complex.norm_real, Real.norm_eq_abs] using Real.abs_cos_le_one q
  have hb : ‖scaledIsotropicRoot ζ q - (1 / 2 : ℂ)‖ ≤
      ‖(Real.cos q : ℂ)‖ * ‖u‖ + ‖ζ‖⁻¹ * ‖u‖ + ‖u‖ ^ 2 / 2 := by
    rw [scaledIsotropicRoot_first_identity hζ q]
    have ha := norm_add_le ((Real.cos q : ℂ) * u - ζ⁻¹ * u) (u ^ 2 / 2)
    have hs := norm_sub_le ((Real.cos q : ℂ) * u) (ζ⁻¹ * u)
    simp only [norm_mul, norm_inv, norm_div, norm_pow, Complex.norm_ofNat] at ha hs
    exact ha.trans (add_le_add hs le_rfl)
  have hsmall : 4 / ‖ζ‖ ^ 2 ≤ 1 / ‖ζ‖ :=
    (div_le_div_iff₀ (sq_pos_of_pos hR) hR).mpr (by nlinarith)
  calc
    _ ≤ _ := hb
    _ ≤ 1 * (2 / ‖ζ‖) + ‖ζ‖⁻¹ * (2 / ‖ζ‖) + (2 / ‖ζ‖) ^ 2 / 2 := by
      gcongr
    _ = 2 / ‖ζ‖ + 4 / ‖ζ‖ ^ 2 := by ring
    _ ≤ 2 / ‖ζ‖ + 1 / ‖ζ‖ := add_le_add le_rfl hsmall
    _ = 3 / ‖ζ‖ := by ring

theorem scaledIsotropicRoot_second_identity {ζ : ℂ} (hζ : 8 < ‖ζ‖) (q : ℝ) :
    scaledIsotropicRoot ζ q - (1 / 2 : ℂ) - (Real.cos q : ℂ) / (2 * ζ) =
      (Real.cos q : ℂ) * ζ⁻¹ * (scaledIsotropicRoot ζ q - (1 / 2 : ℂ)) -
        ζ⁻¹ * ISO.angleRoot (ISO.energy ζ) q +
        (ISO.angleRoot (ISO.energy ζ) q) ^ 2 / 2 := by
  have hz : ζ ≠ 0 := norm_ne_zero_iff.mp (by linarith : ‖ζ‖ ≠ 0)
  conv_lhs => rw [scaledIsotropicRoot_first_identity hζ q]
  unfold scaledIsotropicRoot
  field_simp
  ring

theorem scaledIsotropicRoot_second_error {ζ : ℂ} (hζ : 8 < ‖ζ‖) (q : ℝ) :
    ‖scaledIsotropicRoot ζ q - (1 / 2 : ℂ) - (Real.cos q : ℂ) / (2 * ζ)‖ ≤
      7 / ‖ζ‖ ^ 2 := by
  let u := ISO.angleRoot (ISO.energy ζ) q
  have hR : 0 < ‖ζ‖ := by linarith
  have hu : ‖u‖ ≤ 2 / ‖ζ‖ := isotropic_root_far_bound hζ q
  have hc : ‖(Real.cos q : ℂ)‖ ≤ 1 := by
    simpa only [Complex.norm_real, Real.norm_eq_abs] using Real.abs_cos_le_one q
  have hf := scaledIsotropicRoot_first_error hζ q
  rw [scaledIsotropicRoot_second_identity hζ q]
  have hb : ‖(Real.cos q : ℂ) * ζ⁻¹ * (scaledIsotropicRoot ζ q - (1 / 2 : ℂ)) -
      ζ⁻¹ * u + u ^ 2 / 2‖ ≤
      ‖(Real.cos q : ℂ)‖ * ‖ζ‖⁻¹ * ‖scaledIsotropicRoot ζ q - (1 / 2 : ℂ)‖ +
        ‖ζ‖⁻¹ * ‖u‖ + ‖u‖ ^ 2 / 2 := by
    have ha := norm_add_le
      ((Real.cos q : ℂ) * ζ⁻¹ * (scaledIsotropicRoot ζ q - (1 / 2 : ℂ)) - ζ⁻¹ * u)
      (u ^ 2 / 2)
    have hs := norm_sub_le
      ((Real.cos q : ℂ) * ζ⁻¹ * (scaledIsotropicRoot ζ q - (1 / 2 : ℂ))) (ζ⁻¹ * u)
    simp only [norm_mul, norm_inv, norm_div, norm_pow, Complex.norm_ofNat] at ha hs
    exact ha.trans (add_le_add hs le_rfl)
  calc
    _ ≤ _ := hb
    _ ≤ 1 * ‖ζ‖⁻¹ * (3 / ‖ζ‖) + ‖ζ‖⁻¹ * (2 / ‖ζ‖) + (2 / ‖ζ‖) ^ 2 / 2 := by
      gcongr
    _ = _ := by ring

def twoParticleFactor (ζ : ℂ) (q : ℝ) : ℂ :=
  16 * scaledIsotropicRoot ζ q ^ 4 *
    ((1 + ISO.angleRoot (ISO.energy ζ) q ^ 2) /
      (1 - ISO.angleRoot (ISO.energy ζ) q ^ 2) ^ 5)

theorem twoParticle_denominator_near_one {x : ℂ} (hx : ‖x‖ ≤ 1 / 4) :
    ‖(1 + x) / (1 - x) ^ 5 - 1‖ ≤ 1024 * ‖x‖ := by
  have hx1 : ‖x‖ ≤ 1 := by linarith
  have hd : (1 / 2 : ℝ) ≤ ‖1 - x‖ := by
    have hh := norm_le_norm_sub_add (1 : ℂ) x
    simp only [norm_one] at hh
    linarith
  have hd0 : 1 - x ≠ 0 := norm_ne_zero_iff.mp (by linarith : ‖1 - x‖ ≠ 0)
  have hp : ‖6 - 10 * x + 10 * x ^ 2 - 5 * x ^ 3 + x ^ 4‖ ≤ 32 := by
    have h1 := norm_sub_le (6 : ℂ) (10 * x)
    have h2 := norm_add_le (6 - 10 * x) (10 * x ^ 2)
    have h3 := norm_sub_le (6 - 10 * x + 10 * x ^ 2) (5 * x ^ 3)
    have h4 := norm_add_le (6 - 10 * x + 10 * x ^ 2 - 5 * x ^ 3) (x ^ 4)
    simp only [norm_mul, norm_pow, Complex.norm_ofNat] at h1 h2 h3 h4
    have hx2 := pow_le_one₀ (norm_nonneg x) hx1 (n := 2)
    have hx3 := pow_le_one₀ (norm_nonneg x) hx1 (n := 3)
    have hx4 := pow_le_one₀ (norm_nonneg x) hx1 (n := 4)
    linarith
  have he : (1 + x) / (1 - x) ^ 5 - 1 =
      x * (6 - 10 * x + 10 * x ^ 2 - 5 * x ^ 3 + x ^ 4) / (1 - x) ^ 5 := by
    field_simp
    ring
  rw [he, norm_div, norm_mul, norm_pow]
  calc
    _ ≤ (‖x‖ * 32) / (1 / 2 : ℝ) ^ 5 :=
      div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hp (norm_nonneg x))
        (by norm_num) (pow_le_pow_left₀ (by norm_num) hd 5)
    _ = _ := by ring

theorem scaledIsotropicRoot_quartic_error {ζ : ℂ} (hζ : 8 < ‖ζ‖) (q : ℝ) :
    ‖16 * scaledIsotropicRoot ζ q ^ 4 - 1 - 4 * (Real.cos q : ℂ) / ζ‖ ≤
      2048 / ‖ζ‖ ^ 2 := by
  let v := scaledIsotropicRoot ζ q
  have hv : ‖v‖ ≤ 2 := scaledIsotropicRoot_norm_le hζ q
  have hd : ‖v - (1 / 2 : ℂ)‖ ≤ 3 / ‖ζ‖ := scaledIsotropicRoot_first_error hζ q
  have he : ‖v - (1 / 2 : ℂ) - (Real.cos q : ℂ) / (2 * ζ)‖ ≤ 7 / ‖ζ‖ ^ 2 :=
    scaledIsotropicRoot_second_error hζ q
  have hp : ‖v ^ 2 + v + (3 / 4 : ℂ)‖ ≤ 7 := by
    have h1 := norm_add_le (v ^ 2) v
    have h2 := norm_add_le (v ^ 2 + v) (3 / 4 : ℂ)
    norm_num only [norm_pow, norm_div, Complex.norm_ofNat] at h1 h2
    nlinarith [norm_nonneg v]
  have hid : 16 * v ^ 4 - 1 - 4 * (Real.cos q : ℂ) / ζ =
      8 * (v - (1 / 2 : ℂ) - (Real.cos q : ℂ) / (2 * ζ)) +
        16 * (v - (1 / 2 : ℂ)) ^ 2 * (v ^ 2 + v + 3 / 4) := by ring
  change ‖16 * v ^ 4 - 1 - 4 * (Real.cos q : ℂ) / ζ‖ ≤ _
  rw [hid]
  have hh := norm_add_le
    (8 * (v - (1 / 2 : ℂ) - (Real.cos q : ℂ) / (2 * ζ)))
    (16 * (v - (1 / 2 : ℂ)) ^ 2 * (v ^ 2 + v + 3 / 4))
  simp only [norm_mul, norm_pow, Complex.norm_ofNat] at hh
  calc
    _ ≤ _ := hh
    _ ≤ 8 * (7 / ‖ζ‖ ^ 2) + 16 * (3 / ‖ζ‖) ^ 2 * 7 := by gcongr
    _ = 1064 / ‖ζ‖ ^ 2 := by ring
    _ ≤ _ := by gcongr; norm_num

theorem twoParticleFactor_second_error {ζ : ℂ} (hζ : 8 < ‖ζ‖) (q : ℝ) :
    ‖twoParticleFactor ζ q - 1 - 4 * (Real.cos q : ℂ) / ζ‖ ≤
      (2 : ℝ) ^ 21 / ‖ζ‖ ^ 2 := by
  let v := scaledIsotropicRoot ζ q
  let u := ISO.angleRoot (ISO.energy ζ) q
  let G := (1 + u ^ 2) / (1 - u ^ 2) ^ 5
  have hv : ‖v‖ ≤ 2 := scaledIsotropicRoot_norm_le hζ q
  have hu : ‖u‖ ≤ 2 / ‖ζ‖ := isotropic_root_far_bound hζ q
  have hhalf : ‖u‖ ≤ 1 / 2 := isotropic_root_far_half hζ q
  have husq : ‖u ^ 2‖ ≤ 1 / 4 := by
    rw [norm_pow]
    nlinarith [norm_nonneg u]
  have hG : ‖G - 1‖ ≤ 4096 / ‖ζ‖ ^ 2 := by
    have hh := twoParticle_denominator_near_one husq
    rw [norm_pow] at hh
    calc
      _ ≤ 1024 * ‖u‖ ^ 2 := hh
      _ ≤ 1024 * (2 / ‖ζ‖) ^ 2 := by gcongr
      _ = _ := by ring
  have he : twoParticleFactor ζ q - 1 - 4 * (Real.cos q : ℂ) / ζ =
      (16 * v ^ 4 - 1 - 4 * (Real.cos q : ℂ) / ζ) + 16 * v ^ 4 * (G - 1) := by
    dsimp [twoParticleFactor, G, v, u]
    ring
  have hh := norm_add_le (16 * v ^ 4 - 1 - 4 * (Real.cos q : ℂ) / ζ)
    (16 * v ^ 4 * (G - 1))
  simp only [norm_mul, norm_pow, Complex.norm_ofNat] at hh
  rw [he]
  calc
    _ ≤ _ := hh
    _ ≤ 2048 / ‖ζ‖ ^ 2 + 16 * 2 ^ 4 * (4096 / ‖ζ‖ ^ 2) := by
      exact add_le_add (scaledIsotropicRoot_quartic_error hζ q)
        (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg v) hv 4)
          (by norm_num)) hG (norm_nonneg _) (by norm_num))
    _ = 1050624 / ‖ζ‖ ^ 2 := by ring
    _ ≤ _ := by gcongr; norm_num

end
end LinIsing.UISDC.EqualRatio
