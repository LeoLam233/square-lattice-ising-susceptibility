import IsingCommon.UISDCSpectrumSet

open scoped ComplexConjugate
open Filter Set

namespace LinIsing.UISDC.SpectralLens

private theorem sinh_coordinates (z : ℂ) :
    (Complex.sinh z).re = Real.sinh z.re * Real.cos z.im ∧
    (Complex.sinh z).im = Real.cosh z.re * Real.sin z.im := by
  have h : Complex.sinh z =
      (Real.sinh z.re : ℂ) * (Real.cos z.im : ℂ) +
      (Real.cosh z.re : ℂ) * ((Real.sin z.im : ℂ) * Complex.I) := by
    calc
      Complex.sinh z = Complex.sinh ((z.re : ℂ) + (z.im : ℂ) * Complex.I) := by
        rw [Complex.re_add_im]
      _ = _ := by
        rw [Complex.sinh_add, Complex.cosh_mul_I, Complex.sinh_mul_I,
          Complex.ofReal_sinh, Complex.ofReal_cos, Complex.ofReal_cosh, Complex.ofReal_sin]
  rw [h]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, zero_mul, mul_zero,
    mul_one, add_zero, zero_add, sub_zero, sub_self, and_self]

/-- The real part used in the manuscript, expanded on the fixed-ratio line. -/
theorem sinh_product_real (r : ℝ) (z : ℂ) :
    (Complex.sinh ((r : ℂ) * z) * conj (Complex.sinh z)).re =
      Real.sinh (r * z.re) * Real.sinh z.re * (Real.cos (r * z.im) * Real.cos z.im) +
      Real.cosh (r * z.re) * Real.cosh z.re * (Real.sin (r * z.im) * Real.sin z.im) := by
  obtain ⟨hu, hv⟩ := sinh_coordinates ((r : ℂ) * z)
  obtain ⟨hs, ht⟩ := sinh_coordinates z
  rw [Complex.mul_re, Complex.conj_re, Complex.conj_im, hu, hv, hs, ht]
  simp only [Complex.re_ofReal_mul, Complex.im_ofReal_mul]
  ring

private theorem sinh_product_pos {r x : ℝ} (hr : 0 < r) (hx : x ≠ 0) :
    0 < Real.sinh (r * x) * Real.sinh x := by
  rcases lt_or_gt_of_ne hx with h | h
  · exact mul_pos_of_neg_of_neg (Real.sinh_neg_iff.mpr (mul_neg_of_pos_of_neg hr h))
      (Real.sinh_neg_iff.mpr h)
  · exact mul_pos (Real.sinh_pos_iff.mpr (mul_pos hr h)) (Real.sinh_pos_iff.mpr h)

private theorem sin_product_pos {r y : ℝ} (hr : 0 < r) (hy : y ≠ 0)
    (h1 : |y| ≤ Real.pi / 2) (h2 : |r * y| ≤ Real.pi / 2) :
    0 < Real.sin (r * y) * Real.sin y := by
  have hπ := Real.pi_pos
  rcases lt_or_gt_of_ne hy with h | h
  · exact mul_pos_of_neg_of_neg
      (Real.sin_neg_of_neg_of_neg_pi_lt (mul_neg_of_pos_of_neg hr h) (by linarith [(abs_le.mp h2).1]))
      (Real.sin_neg_of_neg_of_neg_pi_lt h (by linarith [(abs_le.mp h1).1]))
  · exact mul_pos
      (Real.sin_pos_of_pos_of_lt_pi (mul_pos hr h) (by linarith [(abs_le.mp h2).2]))
      (Real.sin_pos_of_pos_of_lt_pi h (by linarith [(abs_le.mp h1).2]))

/-- Strict positivity persists on both closed strip faces, except at the origin. -/
theorem sinh_product_real_pos {r : ℝ} (hr : 0 < r) {z : ℂ} (hz : z ≠ 0)
    (h1 : |z.im| ≤ Real.pi / 2) (h2 : |r * z.im| ≤ Real.pi / 2) :
    0 < (Complex.sinh ((r : ℂ) * z) * conj (Complex.sinh z)).re := by
  rw [sinh_product_real]
  by_cases hy : z.im = 0
  · have hx : z.re ≠ 0 := by
      intro h
      exact hz (Complex.ext (by simpa using h) (by simpa using hy))
    simpa [hy] using sinh_product_pos hr hx
  · have hSS : 0 ≤ Real.sinh (r * z.re) * Real.sinh z.re := by
      by_cases hx : z.re = 0
      · simp [hx]
      · exact (sinh_product_pos hr hx).le
    have hCC := mul_nonneg (Real.cos_nonneg_of_mem_Icc (abs_le.mp h2))
      (Real.cos_nonneg_of_mem_Icc (abs_le.mp h1))
    exact add_pos_of_nonneg_of_pos (mul_nonneg hSS hCC)
      (mul_pos (mul_pos (Real.cosh_pos _) (Real.cosh_pos _)) (sin_product_pos hr hy h1 h2))

theorem div_real_pos {u s : ℂ} (h : 0 < (u * conj s).re) :
    s ≠ 0 ∧ u ≠ 0 ∧ 0 < (u / s).re := by
  have hs : s ≠ 0 := by
    rintro rfl
    simp at h
  have hu : u ≠ 0 := by
    rintro rfl
    simp at h
  refine ⟨hs, hu, ?_⟩
  rw [Complex.div_re, ← add_div]
  apply div_pos _ (Complex.normSq_pos.mpr hs)
  simpa [Complex.mul_re] using h

end LinIsing.UISDC.SpectralLens
