import IsingCommon.ISODispersionJet

/-! Uniform upper-half-plane lower bounds in (8), lines 369–384. The
imaginary part separates the positive quadratic angular direction from
the real line; a triangle estimate then controls the full complex energy. -/
namespace LinIsing.ISO

noncomputable section

theorem upper_quadratic_coercive {d : ℝ} {w : ℂ} (hd : 0 < d) (hw : 0 < w.im) :
    ∃ c : ℝ, 0 < c ∧ ∀ {η : ℂ} {Q : ℝ}, 0 ≤ η.im → 0 ≤ Q →
      c*(‖η‖+Q) ≤ ‖(d : ℂ)*η+w*(Q : ℂ)‖ := by
  let S (η : ℂ) (Q : ℝ) := (d : ℂ)*η + w*(Q : ℂ)
  have hden : 0 < w.im+‖w‖+d := by positivity
  refine ⟨(d*w.im)/(w.im+‖w‖+d), div_pos (mul_pos hd hw) hden, ?_⟩
  intro η Q hη hQ
  have hangle : w.im*Q ≤ ‖S η Q‖ := calc
    _ ≤ (S η Q).im := by
      simp only [S, Complex.add_im, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re,
        mul_zero, zero_mul, add_zero, zero_add]
      linarith [mul_nonneg hd.le hη]
    _ ≤ _ := Complex.im_le_norm _
  have henergy : d*‖η‖ ≤ ‖S η Q‖+‖w‖*Q := calc
    _ = ‖(d : ℂ)*η‖ := by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hd]
    _ = ‖S η Q-w*(Q : ℂ)‖ := by simp [S]
    _ ≤ ‖S η Q‖+‖w*(Q : ℂ)‖ := norm_sub_le _ _
    _ = _ := by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hQ]
  change (d*w.im)/(w.im+‖w‖+d) * (‖η‖+Q) ≤ ‖S η Q‖
  rw [div_mul_eq_mul_div, div_le_iff₀ hden]
  nlinarith [mul_le_mul_of_nonneg_left henergy hw.le, mul_le_mul_of_nonneg_left hangle hd.le,
    mul_le_mul_of_nonneg_left hangle (norm_nonneg w)]

theorem collision_sector_bound {σ : Sign} {n : ℕ} {x q ε : ℝ} (hn : 0 < n)
    (h₀ : 0 < x) (h₂ : x < 2) (hc : isCollision σ x n q) (he : 0 < ε) :
    let d := (n : ℝ)/Real.sin (boundaryPhase x q)
    let h := -phaseCurvature x q/2
    let L := 1+(ε : ℂ)*Complex.I
    ∃ c : ℝ, 0 < c ∧ ∀ {η : ℂ} {Q : ℝ}, 0 ≤ η.im → 0 ≤ Q →
      c*(‖η‖+Q) ≤ ‖(d : ℂ)*η+(h : ℂ)*L^2*(Q : ℂ)‖ := by
  obtain ⟨hd,hh⟩ := collision_quadratic_constants_pos hn h₀ h₂ hc
  apply upper_quadratic_coercive hd
  simp only [pow_two, Complex.mul_im, Complex.mul_re, Complex.add_re, Complex.add_im,
    Complex.ofReal_im, Complex.ofReal_re, Complex.I_re, Complex.I_im, Complex.one_re,
    Complex.one_im, mul_zero, zero_mul, mul_one, add_zero, zero_add, one_mul, sub_zero]
  positivity

end
end LinIsing.ISO
