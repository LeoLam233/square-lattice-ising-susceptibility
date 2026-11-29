import IsingCommon.UISDCGeometry

/-! Physical spectral endpoints of the unsquared parallelogram. The proof
uses precisely the rational Joukowski substitution of lines 329–351. -/
noncomputable section
namespace LinIsing.UISDC.Endpoint
open Set

def ratio (t v : ℂ) : ℂ := Complex.exp v * ((Complex.exp t - 1)/(Complex.exp t + 1))

private theorem exp_sub_ne {t : ℂ} (h : Complex.sinh t ≠ 0) : Complex.exp t-1 ≠ 0 := by
  intro he
  apply h
  rw [Complex.sinh, Complex.exp_neg, sub_eq_zero.mp he]
  norm_num

private theorem exp_add_ne {t : ℂ} (h : Complex.sinh t ≠ 0) : Complex.exp t+1 ≠ 0 := by
  intro he
  apply h
  have ho : Complex.exp t = -1 := by linear_combination he
  rw [Complex.sinh, Complex.exp_neg, ho]
  norm_num

theorem ratio_ne_zero {t : ℂ} (h : Complex.sinh t ≠ 0) (v : ℂ) : ratio t v ≠ 0 :=
  mul_ne_zero (Complex.exp_ne_zero _) (div_ne_zero (exp_sub_ne h) (exp_add_ne h))

/-- The exponential form of tanh(t/2), obtained algebraically without a
global logarithm or a square-root sheet. -/
theorem ratio_half_angle {t : ℂ} (h : Complex.sinh t ≠ 0) (v : ℂ) :
    ratio t v = Complex.exp v * Complex.tanh (t/2) := by
  have e : Complex.exp t = Complex.exp (t/2)^2 := by
    rw [pow_two, ← Complex.exp_add]; congr 1; ring
  have hn : Complex.exp (t/2)^2+1 ≠ 0 := e ▸ exp_add_ne h
  unfold ratio Complex.tanh Complex.sinh Complex.cosh
  rw [Complex.exp_neg, e]
  congr 1
  field_simp [Complex.exp_ne_zero, hn]

theorem ratio_joukowski {t : ℂ} (h : Complex.sinh t ≠ 0) (v : ℂ) :
    (ratio t v + (ratio t v)⁻¹)/2 =
      (Complex.cosh t * Complex.cosh v - Complex.sinh v) / Complex.sinh t := by
  apply (eq_div_iff h).2
  unfold ratio Complex.cosh Complex.sinh
  simp only [Complex.exp_neg]
  field_simp [Complex.exp_ne_zero, exp_sub_ne h, exp_add_ne h]
  ring

private theorem exp_coordinates (t : ℂ) :
    ‖Complex.exp t+1‖^2 = 2*Real.exp t.re*(Real.cosh t.re+Real.cos t.im) ∧
    ‖Complex.exp t-1‖^2 = 2*Real.exp t.re*(Real.cosh t.re-Real.cos t.im) := by
  have ha : Real.exp t.re ^ 2 + 1 = 2*Real.exp t.re*Real.cosh t.re := by
    rw [Real.cosh_eq,Real.exp_neg]
    field_simp
  constructor
  · rw [Complex.sq_norm,Complex.normSq_add]
    simp only [map_one, mul_one, Complex.exp_re,
      Complex.normSq_eq_norm_sq, Complex.norm_exp]
    linarith
  · rw [Complex.sq_norm,Complex.normSq_sub]
    simp only [map_one, mul_one, Complex.exp_re,
      Complex.normSq_eq_norm_sq, Complex.norm_exp]
    linarith

private theorem real_unit_ratio_iff {t : ℂ} (ht : Complex.sinh t ≠ 0) (v : ℂ) :
    ‖ratio t v‖ = 1 ↔ Real.cos t.im = Real.cosh t.re * Real.tanh v.re := by
  have hden : 0 < ‖Complex.exp t+1‖ := norm_pos_iff.mpr (exp_add_ne ht)
  have hex : 0 < Real.exp t.re := Real.exp_pos _
  have hey : 0 < Real.exp v.re := Real.exp_pos _
  have hsum : Real.exp v.re ^ 2+1 ≠ 0 := by positivity
  have tan : Real.tanh v.re = (Real.exp v.re ^ 2-1)/(Real.exp v.re ^ 2+1) := by
    rw [Real.tanh_eq,Real.exp_neg]
    field_simp
  rw [ratio, norm_mul, norm_div, Complex.norm_exp, ← mul_div_assoc, div_eq_one_iff_eq hden.ne',
      ← sq_eq_sq₀ (mul_nonneg hey.le (norm_nonneg _)) hden.le, mul_pow,
      (exp_coordinates t).1, (exp_coordinates t).2, tan, ← mul_div_assoc, eq_div_iff hsum]
  constructor <;> intro he
  · have h' : (Real.exp v.re ^ 2 * (Real.cosh t.re - Real.cos t.im) -
        (Real.cosh t.re + Real.cos t.im)) * (2*Real.exp t.re) = 0 := by linarith
    have hz := (mul_eq_zero.mp h').resolve_right (mul_pos zero_lt_two hex).ne'
    linarith
  · linear_combination -(2*Real.exp t.re)*he

/-- S=0 forces both sides of the endpoint criterion to fail. -/
private theorem zero_axis {t : ℂ} (ht : Complex.sinh t = 0) (v : ℂ) :
    ¬ (∃ a ∈ Icc (-1:ℝ) 1, Complex.cosh t*Complex.cosh v =
      Complex.sinh t*(a:ℂ)+Complex.sinh v) ∧
    Real.cos t.im ≠ Real.cosh t.re * Real.tanh v.re := by
  have hT : Complex.cosh t^2 = 1 := by simp [Complex.cosh_sq,ht]
  have hsq := norm_sinh_sq t
  rw [ht, norm_zero, zero_pow (by decide)] at hsq
  constructor
  · rintro ⟨a,_,ha⟩
    rw [ht, zero_mul, zero_add] at ha
    have hv := congrArg (fun z : ℂ => z^2) ha
    simp only [mul_pow,hT,one_mul,Complex.cosh_sq] at hv
    exact one_ne_zero (by linear_combination hv : (1:ℂ)=0)
  · intro he
    have hch := Real.cosh_pos t.re
    have hl : |Real.tanh v.re| < 1 := by
      rw [Real.tanh_eq_sinh_div_cosh, abs_div, abs_of_pos (Real.cosh_pos _), div_lt_one (Real.cosh_pos _)]
      exact abs_lt.mpr ⟨by linarith [Real.sinh_lt_cosh (-v.re), Real.sinh_neg v.re, Real.cosh_neg v.re],
        Real.sinh_lt_cosh _⟩
    have hs : Real.tanh v.re ^2 < 1 := by nlinarith [sq_abs (Real.tanh v.re),abs_nonneg (Real.tanh v.re)]
    rw [he,mul_pow] at hsq
    nlinarith [mul_pos (pow_pos hch 2) (sub_pos.mpr hs)]

theorem positive_incidence (t v : ℂ) :
    (∃ a ∈ Icc (-1:ℝ) 1, Complex.cosh t*Complex.cosh v =
      Complex.sinh t*(a:ℂ)+Complex.sinh v) ↔
    Real.cos t.im = Real.cosh t.re * Real.tanh v.re := by
  by_cases ht : Complex.sinh t = 0
  · exact iff_of_false (zero_axis ht v).1 (zero_axis ht v).2
  calc
    _ ↔ (∃ a ∈ Icc (-1:ℝ) 1, (ratio t v+(ratio t v)⁻¹)/2 = (a:ℂ)) := by
      rw [ratio_joukowski ht]
      constructor <;> rintro ⟨a,ha,he⟩ <;> refine ⟨a,ha,?_⟩
      · apply (div_eq_iff ht).2
        linear_combination he
      · have he' := (div_eq_iff ht).1 he
        linear_combination he'
    _ ↔ _ := (joukowski_unit_iff _ (ratio_ne_zero ht v)).trans (real_unit_ratio_iff ht v)

def incident (t v : ℂ) : Prop :=
  (∃ a ∈ Icc (-1:ℝ) 1, Complex.cosh t*Complex.cosh v =
      Complex.sinh t*(a:ℂ)+Complex.sinh v) ∨
  (∃ a ∈ Icc (-1:ℝ) 1, Complex.cosh t*Complex.cosh v =
      Complex.sinh t*(a:ℂ)-Complex.sinh v)

theorem signed_incidence (t v : ℂ) :
    incident t v ↔ Real.cosh v.re^2*Real.cos t.im^2 -
        Real.cosh t.re^2*Real.sinh v.re^2=0 := by
  have neg := positive_incidence t (-v)
  simp only [Complex.cosh_neg, Complex.sinh_neg, ← sub_eq_add_neg, Complex.neg_re,
    Real.tanh_neg, mul_neg] at neg
  rw [incident,positive_incidence,neg, ← sq_eq_sq_iff_eq_or_eq_neg,Real.tanh_eq_sinh_div_cosh,
    mul_pow,div_pow]
  rw [← mul_div_assoc, eq_div_iff (pow_ne_zero 2 (Real.cosh_pos _).ne')]
  constructor <;> intro h <;> linear_combination h

/-- The complete two signs and both axes identify the original unsquared
endpoint set. This assertion also covers collapsed directions S=0 or T=0. -/
theorem full_endpoint_equivalence (K : Coupling) :
    F₁ K * F₂ K = 0 ↔
    (∃ a ∈ Icc (-1:ℝ) 1, A K = S K*(a:ℂ)+T K ∨ A K = S K*(a:ℂ)-T K) ∨
    (∃ b ∈ Icc (-1:ℝ) 1, A K = T K*(b:ℂ)+S K ∨ A K = T K*(b:ℂ)-S K) := by
  have swap : Complex.cosh (w K)*Complex.cosh (z K) = A K := mul_comm _ _
  rw [mul_eq_zero]
  unfold F₁ F₂
  rw [← signed_incidence (z K) (w K),← signed_incidence (w K) (z K)]
  unfold incident
  rw [swap]
  constructor
  · rintro ((⟨a,ha,e⟩ | ⟨a,ha,e⟩) | (⟨b,hb,e⟩ | ⟨b,hb,e⟩))
    · exact Or.inl ⟨a,ha,Or.inl e⟩
    · exact Or.inl ⟨a,ha,Or.inr e⟩
    · exact Or.inr ⟨b,hb,Or.inl e⟩
    · exact Or.inr ⟨b,hb,Or.inr e⟩
  · rintro (⟨a,ha,e|e⟩ | ⟨b,hb,e|e⟩)
    · exact Or.inl (Or.inl ⟨a,ha,e⟩)
    · exact Or.inl (Or.inr ⟨a,ha,e⟩)
    · exact Or.inr (Or.inl ⟨b,hb,e⟩)
    · exact Or.inr (Or.inr ⟨b,hb,e⟩)

theorem endpoint_mem_spectrum (K : Coupling) (h : F₁ K*F₂ K=0) : K ∈ spectrum := by
  rcases (full_endpoint_equivalence K).1 h with ⟨a,ha,e|e⟩ | ⟨b,hb,e|e⟩
  · exact ⟨a,ha,1,⟨by norm_num,by norm_num⟩,by simpa using e⟩
  · exact ⟨a,ha,-1,⟨by norm_num,by norm_num⟩,by simpa [sub_eq_add_neg] using e⟩
  · exact ⟨1,⟨by norm_num,by norm_num⟩,b,hb,by simpa [add_comm] using e⟩
  · exact ⟨-1,⟨by norm_num,by norm_num⟩,b,hb,by simpa [sub_eq_add_neg,add_comm] using e⟩

end LinIsing.UISDC.Endpoint
