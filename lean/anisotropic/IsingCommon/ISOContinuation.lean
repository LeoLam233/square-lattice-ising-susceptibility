import IsingCommon.ISOObjects
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! Match the upper local square root to the *physical* disk root by continuity
and the imaginary part of the dispersion equation. Evaluate the one-body factor
with the physical sign at each interior collision. -/
namespace LinIsing.ISO

noncomputable section
open Filter
open scoped Topology

theorem complex_sin_cos_squares (ψ : ℝ) :
    (Real.sin ψ : ℂ)^2 + (Real.cos ψ : ℂ)^2 = 1 := by
  exact_mod_cast Real.sin_sq_add_cos_sq ψ

theorem upperRoot_continuous_at_angle {ψ : ℝ} (h₀ : 0 < ψ) (hπ : ψ < Real.pi) :
    ContinuousAt upperRoot (Real.cos ψ : ℂ) := by
  have hsin := Real.sin_pos_of_pos_of_lt_pi h₀ hπ
  have hz : 1 - (Real.cos ψ : ℂ)^2 ∈ Complex.slitPlane := by
    have hz' : 1 - (Real.cos ψ : ℂ)^2 = (((Real.sin ψ)^2 : ℝ) : ℂ) := by
      exact_mod_cast (show 1 - Real.cos ψ ^ 2 = Real.sin ψ ^ 2 by
        linarith [Real.sin_sq_add_cos_sq ψ])
    rw [hz']
    exact Or.inl (by exact sq_pos_of_pos hsin)
  have hbase : ContinuousAt (fun w : ℂ => 1 - w^2) (Real.cos ψ : ℂ) := by fun_prop
  have hpow : ContinuousAt (fun w : ℂ => (1 - w^2) ^ (2⁻¹ : ℂ)) (Real.cos ψ : ℂ) :=
    hbase.cpow continuousAt_const hz
  exact continuousAt_id.sub ((continuousAt_const (y := Complex.I)).mul hpow)

theorem upperRoot_im_at_angle {ψ : ℝ} (h₀ : 0 < ψ) (hπ : ψ < Real.pi) :
    (upperRoot (Real.cos ψ : ℂ)).im = -Real.sin ψ := by
  rw [upperRoot_at_angle h₀ hπ]
  simp [Complex.mul_im, Complex.sin_ofReal_re]

/-- A root with negative imaginary part at an upper-half-plane energy lies
strictly inside the unit circle. This disambiguates the physical sheet. -/
theorem root_inside_of_imaginary_signs {W u : ℂ} (h : solvesDispersion W u)
    (hW : 0 < W.im) (hu : u.im < 0) : ‖u‖ < 1 := by
  have he := congrArg Complex.im (dispersion_sum h)
  simp only [Complex.add_im, Complex.inv_im, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat,
    zero_mul, add_zero, Complex.normSq_eq_norm_sq] at he
  by_contra! hbad
  have hsq : 1 ≤ ‖u‖ ^ 2 := by nlinarith [sq_nonneg (‖u‖ - 1)]
  have hinv : 1 / ‖u‖ ^ 2 ≤ 1 := by simpa using one_div_le_one_div_of_le zero_lt_one hsq
  have hl := mul_nonpos_of_nonpos_of_nonneg hu.le (sub_nonneg.mpr hinv)
  have hfactor : u.im + -u.im / ‖u‖ ^ 2 = u.im * (1 - 1 / ‖u‖ ^ 2) := by ring
  rw [hfactor] at he
  linarith

/-- The formula used in the collision chart really continues the physical
open-disk solution from above, for every interior ψ. -/
theorem upperRoot_eq_diskRoot_near_angle {ψ : ℝ} (h₀ : 0 < ψ) (hπ : ψ < Real.pi) :
    ∀ᶠ W in 𝓝 (Real.cos ψ : ℂ), 0 < W.im → upperRoot W = diskRoot W := by
  have hc : ContinuousAt (fun W : ℂ => (upperRoot W).im) (Real.cos ψ : ℂ) :=
    Complex.continuous_im.continuousAt.comp (upperRoot_continuous_at_angle h₀ hπ)
  have hneg : (upperRoot (Real.cos ψ : ℂ)).im < 0 := by
    rw [upperRoot_im_at_angle h₀ hπ]
    exact neg_neg_of_pos (Real.sin_pos_of_pos_of_lt_pi h₀ hπ)
  filter_upwards [hc.eventually_lt continuousAt_const hneg] with W hu hW
  exact (diskRoot_unique (Or.inl hW.ne') (upperRoot_solves W)
    (root_inside_of_imaginary_signs (upperRoot_solves W) hW hu)).symm

theorem oneBody_at_interior_angle {ψ : ℝ} (h₀ : 0 < ψ) (hπ : ψ < Real.pi) :
    oneBody (upperRoot (Real.cos ψ : ℂ)) = (Complex.I * (Real.sin ψ : ℂ))⁻¹ := by
  let u := upperRoot (Real.cos ψ : ℂ)
  have hu : u ≠ 0 := dispersion_ne_zero (upperRoot_solves _)
  have hs : (Real.sin ψ : ℂ) ≠ 0 := by exact_mod_cast (Real.sin_pos_of_pos_of_lt_pi h₀ hπ).ne'
  have hd : 1 - u ^ 2 = 2 * u * (Complex.I * (Real.sin ψ : ℂ)) := by
    dsimp [u]
    rw [upperRoot_at_angle h₀ hπ]
    calc
      _ = 2 * ((Real.cos ψ : ℂ) - Complex.I * (Real.sin ψ : ℂ)) *
          (Complex.I * (Real.sin ψ : ℂ)) +
          (1 - (Real.cos ψ : ℂ)^2 + Complex.I^2 * (Real.sin ψ : ℂ)^2) := by ring
      _ = _ := by rw [Complex.I_sq]; linear_combination -(complex_sin_cos_squares ψ)
  change 2 * u / (1 - u^2) = _
  rw [hd]
  field_simp

@[simp] theorem signValue_sq (σ : Sign) : (signValue σ)^2 = 1 := by cases σ <;> norm_num [signValue]

theorem resonant_upperRoot_power {σ : Sign} {n : ℕ} {ψ : ℝ} (h₀ : 0 < ψ)
    (hπ : ψ < Real.pi) (hgrid : onGrid σ n ψ) :
    upperRoot (Real.cos ψ : ℂ) ^ n = signValue σ := by
  rw [upperRoot_at_angle_exp h₀ hπ, Complex.exp_neg, inv_pow, hgrid]
  cases σ <;> simp [signValue]

end
end LinIsing.ISO
