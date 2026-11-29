import IsingCommon.UISDCSpectrumSet

open scoped ComplexConjugate

namespace LinIsing.UISDC.SpectralCollinear

/-- The polar computation from the manuscript in real and imaginary
coordinates, before choosing a representing pair. -/
theorem polar_square {a s t : ℂ} {r : ℝ} (hs : s ≠ 0) (ht : t = (r : ℂ) * s)
    (hA : a ^ 2 = (1 + s ^ 2) * (1 + t ^ 2)) (hp : ‖s * t‖ = 1) :
    (a / s) ^ 2 = ((1 + r ^ 2 + 2 * |r| * Real.cos (2 * s.arg) : ℝ) : ℂ) := by
  have hnorm : |r| * ‖s‖ ^ 2 = 1 := by
    rw [ht, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs] at hp
    linear_combination hp
  have hmul : ((|r| : ℝ) : ℂ) * (s * conj s) = 1 := by
    rw [Complex.mul_conj, ← Complex.ofReal_mul]
    have hns : Complex.normSq s = ‖s‖ ^ 2 := Complex.sq_norm s |>.symm
    rw [hns, hnorm, Complex.ofReal_one]
  have hinv : s⁻¹ = ((|r| : ℝ) : ℂ) * conj s := by
    calc
      s⁻¹ = s⁻¹ * (((|r| : ℝ) : ℂ) * (s * conj s)) := by rw [hmul, mul_one]
      _ = _ := by field_simp [hs]
  have hr2 : (r : ℂ) ^ 2 = ((|r| : ℝ) : ℂ) ^ 2 := by exact_mod_cast (sq_abs r).symm
  have hcos : ‖s‖ ^ 2 * Real.cos (2 * s.arg) = s.re ^ 2 - s.im ^ 2 := by
    calc
      _ = (‖s‖ * Real.cos s.arg) ^ 2 - (‖s‖ * Real.sin s.arg) ^ 2 := by
        rw [two_mul, Real.cos_add]
        ring
      _ = _ := by rw [Complex.norm_mul_cos_arg, Complex.norm_mul_sin_arg]
  have hrθ : |r| ^ 2 * (s.re ^ 2 - s.im ^ 2) = |r| * Real.cos (2 * s.arg) := by
    rw [← hcos]
    calc
      _ = |r| * (|r| * ‖s‖ ^ 2) * Real.cos (2 * s.arg) := by ring
      _ = _ := by rw [hnorm, mul_one]
  have hrθc := congrArg Complex.ofReal hrθ
  push_cast at hrθc
  have hsum : s ^ 2 + (conj s) ^ 2 = 2 * ((s.re ^ 2 - s.im ^ 2 : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [pow_two, Complex.mul_re, Complex.mul_im] <;> ring
  calc
    (a / s) ^ 2 = s⁻¹ ^ 2 + 1 + (r : ℂ) ^ 2 + (r : ℂ) ^ 2 * s ^ 2 := by
      rw [div_pow, hA, ht]
      field_simp [hs]
      ring
    _ = 1 + (r : ℂ) ^ 2 + ((|r| : ℝ) : ℂ) ^ 2 * (s ^ 2 + (conj s) ^ 2) := by
      rw [hinv, hr2]
      ring
    _ = 1 + (r : ℂ) ^ 2 + 2 * (((|r| : ℝ) : ℂ) ^ 2 * ((s.re : ℂ) ^ 2 - (s.im : ℂ) ^ 2)) := by
      rw [hsum]
      push_cast
      ring
    _ = _ := by
      rw [hrθc]
      push_cast
      ring

end LinIsing.UISDC.SpectralCollinear
