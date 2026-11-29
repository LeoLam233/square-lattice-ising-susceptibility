import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The couplings below are the physical K_x,K_y, before multiplying by two.
The spectral representation uses two independent real coefficients. -/
noncomputable section
namespace LinIsing.UISDC

abbrev Coupling := ℂ × ℂ

def z (K : Coupling) : ℂ := 2 * K.1
def w (K : Coupling) : ℂ := 2 * K.2
def S (K : Coupling) : ℂ := Complex.sinh (z K)
def T (K : Coupling) : ℂ := Complex.sinh (w K)
def A (K : Coupling) : ℂ := Complex.cosh (z K) * Complex.cosh (w K)
def p (K : Coupling) : ℂ := S K * T K

def spectrum : Set Coupling :=
  {K | ∃ a ∈ Set.Icc (-1 : ℝ) 1, ∃ b ∈ Set.Icc (-1 : ℝ) 1,
    A K = S K * (a : ℂ) + T K * (b : ℂ)}

def domainH : Set Coupling :=
  {K | |(z K).im| < Real.pi / 2 ∧ |(w K).im| < Real.pi / 2 ∧
    Real.cosh (z K).re * Real.tanh |(w K).re| < Real.cos (z K).im ∧
    Real.cosh (w K).re * Real.tanh |(z K).re| < Real.cos (w K).im}

def domainL : Set Coupling :=
  {K | 0 < (z K).re ∧ 0 < (w K).re ∧
    |Real.cos (z K).im| < Real.cosh (z K).re * Real.tanh (w K).re ∧
    |Real.cos (w K).im| < Real.cosh (w K).re * Real.tanh (z K).re}

def F₁ (K : Coupling) : ℝ :=
  Real.cosh (w K).re ^ 2 * Real.cos (z K).im ^ 2 -
    Real.cosh (z K).re ^ 2 * Real.sinh (w K).re ^ 2

def F₂ (K : Coupling) : ℝ :=
  Real.cosh (z K).re ^ 2 * Real.cos (w K).im ^ 2 -
    Real.cosh (w K).re ^ 2 * Real.sinh (z K).re ^ 2

def slice (ratio : ℝ) (t : ℂ) : Coupling := (t / 2, (ratio : ℂ) * t / 2)

@[simp] theorem slice_z (ratio : ℝ) (t : ℂ) : z (slice ratio t) = t := by
  unfold z slice
  ring

@[simp] theorem slice_w (ratio : ℝ) (t : ℂ) : w (slice ratio t) = (ratio : ℂ) * t := by
  unfold w slice
  ring

/-- The corner identity before choosing a physical component. -/
theorem corner_identity (K : Coupling) (δ : ℂ) (hδ : δ ^ 2 = 1) :
    A K ^ 2 - (S K + δ * T K) ^ 2 = (p K - δ) ^ 2 := by
  unfold A S T p
  unfold S T
  rw [mul_pow, Complex.cosh_sq, Complex.cosh_sq]
  linear_combination ((Complex.sinh (w K)) ^ 2 * (-1) - 1) * hδ

theorem real_profile_identity (x u : ℝ) :
    (Real.cosh x * Real.tanh u) ^ 2 - 1 =
      ((Real.sinh x * Real.sinh u) ^ 2 - 1) / (Real.cosh u) ^ 2 := by
  rw [Real.tanh_eq_sinh_div_cosh]
  field_simp [ne_of_gt (Real.cosh_pos u)]
  rw [Real.cosh_sq, Real.cosh_sq]
  ring

/-- The squared norm in real and imaginary dispersion coordinates. -/
theorem norm_sinh_sq (t : ℂ) :
    ‖Complex.sinh t‖ ^ 2 = Real.cosh t.re ^ 2 - Real.cos t.im ^ 2 := by
  have hs : Complex.sinh t =
      (Real.sinh t.re : ℂ) * Real.cos t.im +
      (Real.cosh t.re : ℂ) * (Real.sin t.im * Complex.I) := by
    calc
      Complex.sinh t = Complex.sinh ((t.re : ℂ) + t.im * Complex.I) :=
        congrArg Complex.sinh (Complex.re_add_im t).symm
      _ = _ := by
        simp only [Complex.sinh_add, Complex.cosh_mul_I, Complex.sinh_mul_I,
          Complex.ofReal_sinh, Complex.ofReal_cosh, Complex.ofReal_sin, Complex.ofReal_cos]
  rw [hs, Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, mul_zero,
    mul_one, add_zero, zero_add, sub_zero, sub_self]
  linear_combination (Real.sin t.im ^ 2 - 1) * (Real.cosh_sq t.re) +
    (Real.sinh t.re ^ 2 + 1) * (Real.sin_sq_add_cos_sq t.im)

theorem norm_p_sq (K : Coupling) :
    ‖p K‖ ^ 2 = (Real.cosh (z K).re ^ 2 - Real.cos (z K).im ^ 2) *
      (Real.cosh (w K).re ^ 2 - Real.cos (w K).im ^ 2) := by
  rw [p, S, T, norm_mul, mul_pow, norm_sinh_sq, norm_sinh_sq]

private theorem square_free_reciprocal_root {s : ℂ} {u : ℝ}
    (hu : u ∈ Set.Icc (-2 : ℝ) 2) (h : s ^ 2 - (u : ℂ) * s + 1 = 0) :
    ‖s‖ = 1 := by
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp only [pow_two, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.one_re,
    Complex.zero_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hre
  simp only [pow_two, Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.one_im,
    Complex.zero_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] at him
  have factor : s.im * (2 * s.re - u) = 0 := by linarith
  have hn : ‖s‖ ^ 2 = s.re ^ 2 + s.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  rcases mul_eq_zero.mp factor with hi | hu'
  · rw [hi] at hre hn
    by_cases hx : 0 ≤ s.re
    · have eq0 : (s.re - 1)^2 = 0 := by
        nlinarith [sq_nonneg (s.re - 1), mul_nonneg (sub_nonneg.mpr hu.2) hx]
      have : s.re - 1 = 0 := by simpa using eq0
      nlinarith [norm_nonneg s]
    · have eq0 : (s.re + 1)^2 = 0 := by
        nlinarith [sq_nonneg (s.re + 1), mul_nonpos_of_nonneg_of_nonpos
          (show 0 ≤ u + 2 by linarith [hu.1]) (le_of_not_ge hx)]
      have : s.re + 1 = 0 := by simpa using eq0
      nlinarith [norm_nonneg s]
  · have : u = 2 * s.re := by linarith
    rw [this] at hre
    nlinarith [norm_nonneg s]

/-- A nonzero Joukowski argument maps to the real interval exactly on the unit circle. -/
theorem joukowski_unit_iff (s : ℂ) (hs : s ≠ 0) :
    (∃ a ∈ Set.Icc (-1 : ℝ) 1, (s + s⁻¹) / 2 = (a : ℂ)) ↔ ‖s‖ = 1 := by
  constructor
  · rintro ⟨a, ha, h⟩
    apply square_free_reciprocal_root (u := 2*a)
    · constructor <;> linarith [ha.1, ha.2]
    · push_cast
      field_simp [hs] at h
      linear_combination h
  · intro hn
    have hnorm := Complex.abs_re_le_norm s
    rw [hn] at hnorm
    refine ⟨s.re, abs_le.mp hnorm, ?_⟩
    rw [Complex.inv_eq_conj hn, Complex.add_conj]
    push_cast
    ring

/-- The unsquared diagonal spectral preimage, including the point s=0. -/
theorem diagonal_spectrum_iff (t : ℂ) :
    slice 1 t ∈ spectrum ↔ ‖Complex.sinh t‖ = 1 := by
  change (∃ a ∈ Set.Icc (-1 : ℝ) 1, ∃ b ∈ Set.Icc (-1 : ℝ) 1,
    A (slice 1 t) = S (slice 1 t) * (a : ℂ) + T (slice 1 t) * (b : ℂ)) ↔ _
  simp only [A, S, T, slice_z, slice_w, Complex.ofReal_one, one_mul, ← sq, Complex.cosh_sq]
  constructor
  · rintro ⟨a, ha, b, hb, h⟩
    apply square_free_reciprocal_root (u:=a+b)
    · constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]
    · push_cast
      linear_combination h
  · intro hn
    have hs : Complex.sinh t ≠ 0 := fun h => by simp [h] at hn
    obtain ⟨a, ha, hem⟩ := (joukowski_unit_iff _ hs).2 hn
    refine ⟨a, ha, a, ha, ?_⟩
    field_simp [hs] at hem
    linear_combination hem


/-- On the high-temperature component the first (respectively, second)
profile has positive endpoint discriminant, including when a real part vanishes. -/
private theorem positive_factor {x u y : ℝ}
    (h : Real.cosh x * Real.tanh |u| < Real.cos y) :
    Real.cosh x ^ 2 * Real.sinh u ^ 2 < Real.cosh u ^ 2 * Real.cos y ^ 2 := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.cosh_abs, ← Real.abs_sinh, ← mul_div_assoc,
    div_lt_iff₀ (Real.cosh_pos _)] at h
  have hs := pow_lt_pow_left₀ h
    (mul_nonneg (Real.cosh_pos x).le (abs_nonneg (Real.sinh u))) (by decide : 2 ≠ 0)
  simpa only [mul_pow, sq_abs, mul_comm (Real.cos y ^ 2)] using hs

private theorem negative_factor {x u y : ℝ}
    (h : |Real.cos y| < Real.cosh x * Real.tanh u) :
    Real.cosh u ^ 2 * Real.cos y ^ 2 < Real.cosh x ^ 2 * Real.sinh u ^ 2 := by
  rw [Real.tanh_eq_sinh_div_cosh, ← mul_div_assoc, lt_div_iff₀ (Real.cosh_pos _)] at h
  have hs := pow_lt_pow_left₀ h
    (mul_nonneg (abs_nonneg (Real.cos y)) (Real.cosh_pos u).le) (by decide : 2 ≠ 0)
  simpa only [mul_pow, sq_abs, mul_comm (Real.cos y ^ 2)] using hs

theorem endpoint_factors_pos_of_high {K : Coupling} (h : K ∈ domainH) :
    0 < F₁ K ∧ 0 < F₂ K := by
  exact ⟨sub_pos.mpr (positive_factor h.2.2.1), sub_pos.mpr (positive_factor h.2.2.2)⟩

theorem endpoint_factors_neg_of_low {K : Coupling} (h : K ∈ domainL) :
    F₁ K < 0 ∧ F₂ K < 0 := by
  exact ⟨sub_neg.mpr (negative_factor h.2.2.1), sub_neg.mpr (negative_factor h.2.2.2)⟩

private theorem norm_times_cosh_identity (s u : ℂ) :
    ‖Complex.sinh s‖ ^ 2 * Real.cosh u.re ^ 2 =
      Real.cosh s.re ^ 2 -
        (Real.cosh u.re ^ 2 * Real.cos s.im ^ 2 -
         Real.cosh s.re ^ 2 * Real.sinh u.re ^ 2) := by
  rw [norm_sinh_sq, Real.cosh_sq u.re]
  ring

theorem norm_p_lt_one_of_factors {K : Coupling} (h₁ : 0 < F₁ K) (h₂ : 0 < F₂ K) :
    ‖p K‖ < 1 := by
  have hx : ‖S K‖^2 * Real.cosh (w K).re ^ 2 < Real.cosh (z K).re ^ 2 := by
    rw [S, norm_times_cosh_identity]
    exact sub_lt_self _ h₁
  have hy : ‖T K‖^2 * Real.cosh (z K).re ^ 2 < Real.cosh (w K).re ^ 2 := by
    rw [T, norm_times_cosh_identity]
    exact sub_lt_self _ h₂
  have hc : 0 < Real.cosh (z K).re ^ 2 := pow_pos (Real.cosh_pos _) _
  have hxy : ‖S K‖^2 * ‖T K‖^2 * Real.cosh (z K).re^2 < 1 * Real.cosh (z K).re^2 := by
    rw [mul_assoc, one_mul]
    exact (mul_le_mul_of_nonneg_left hy.le (sq_nonneg _)).trans_lt hx
  have hp := (mul_lt_mul_iff_left₀ hc).mp hxy
  rw [p, norm_mul]
  apply (sq_lt_sq₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) zero_le_one).mp
  simpa [mul_pow] using hp

theorem one_lt_norm_p_of_factors {K : Coupling} (h₁ : F₁ K < 0) (h₂ : F₂ K < 0) :
    1 < ‖p K‖ := by
  have hx : Real.cosh (z K).re ^ 2 < ‖S K‖^2 * Real.cosh (w K).re ^ 2 := by
    rw [S, norm_times_cosh_identity]
    change _ < _ - F₁ K
    linarith
  have hy : Real.cosh (w K).re ^ 2 < ‖T K‖^2 * Real.cosh (z K).re ^ 2 := by
    rw [T, norm_times_cosh_identity]
    change _ < _ - F₂ K
    linarith
  have hc : 0 < Real.cosh (z K).re ^ 2 := pow_pos (Real.cosh_pos _) _
  have hxy : 1 * Real.cosh (z K).re^2 < ‖S K‖^2 * ‖T K‖^2 * Real.cosh (z K).re^2 := by
    rw [mul_assoc, one_mul]
    exact hx.trans_le (mul_le_mul_of_nonneg_left hy.le (sq_nonneg _))
  have hp := (mul_lt_mul_iff_left₀ hc).mp hxy
  rw [p, norm_mul]
  apply (sq_lt_sq₀ zero_le_one (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
  simpa [mul_pow] using hp

theorem physical_moduli :
    (∀ K ∈ domainH, ‖p K‖ < 1) ∧ (∀ K ∈ domainL, 1 < ‖p K‖) := by
  constructor
  · intro K h
    exact norm_p_lt_one_of_factors (endpoint_factors_pos_of_high h).1
      (endpoint_factors_pos_of_high h).2
  · intro K h
    exact one_lt_norm_p_of_factors (endpoint_factors_neg_of_low h).1
      (endpoint_factors_neg_of_low h).2

/-- Real positive couplings reduce to a single signed product condition:
both domain inequalities must still hold. -/
private theorem profile_comparison {x u : ℝ} (hx : 0 < x) (hu : 0 < u) :
    (Real.cosh x * Real.tanh u < 1 ↔ Real.sinh x * Real.sinh u < 1) ∧
    (1 < Real.cosh x * Real.tanh u ↔ 1 < Real.sinh x * Real.sinh u) := by
  have hd : 0 < Real.cosh u ^ 2 := pow_pos (Real.cosh_pos _) _
  have hr : 0 ≤ Real.cosh x * Real.tanh u := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact mul_nonneg (Real.cosh_pos _).le (div_nonneg (Real.sinh_pos_iff.mpr hu).le (Real.cosh_pos _).le)
  have hp := mul_nonneg (Real.sinh_pos_iff.mpr hx).le (Real.sinh_pos_iff.mpr hu).le
  have hf := real_profile_identity x u
  constructor
  · calc
      _ ↔ (Real.cosh x * Real.tanh u)^2 - 1 < 0 := by
        rw [sub_neg]; simpa using (sq_lt_sq₀ hr zero_le_one).symm
      _ ↔ _ := by
        rw [hf, div_lt_iff₀ hd, zero_mul, sub_neg]
        simpa using (sq_lt_sq₀ hp zero_le_one)
  · calc
      _ ↔ 0 < (Real.cosh x * Real.tanh u)^2 - 1 := by
        rw [sub_pos]; simpa using (sq_lt_sq₀ zero_le_one hr).symm
      _ ↔ _ := by
        rw [hf, div_pos_iff_of_pos_right hd, sub_pos]
        simpa using (sq_lt_sq₀ zero_le_one hp)

theorem high_real_iff {x u : ℝ} (hx : 0 < x) (hu : 0 < u) :
    (((x : ℂ) / 2, (u : ℂ) / 2) : Coupling) ∈ domainH ↔ Real.sinh x * Real.sinh u < 1 := by
  have he (a : ℝ) : 2 * ((a : ℂ) / 2) = (a : ℂ) := by ring
  simp only [domainH, Set.mem_ofPred_eq, z, w, he, Complex.ofReal_re, Complex.ofReal_im,
    abs_zero, Real.cos_zero, abs_of_pos hx, abs_of_pos hu]
  have hπ : 0 < Real.pi / 2 := half_pos Real.pi_pos
  rw [(profile_comparison hx hu).1, (profile_comparison hu hx).1, mul_comm (Real.sinh u)]
  tauto

theorem low_real_iff {x u : ℝ} (hx : 0 < x) (hu : 0 < u) :
    (((x : ℂ) / 2, (u : ℂ) / 2) : Coupling) ∈ domainL ↔ 1 < Real.sinh x * Real.sinh u := by
  have he (a : ℝ) : 2 * ((a : ℂ) / 2) = (a : ℂ) := by ring
  simp only [domainL, Set.mem_ofPred_eq, z, w, he, Complex.ofReal_re, Complex.ofReal_im,
    Real.cos_zero, abs_one]
  rw [(profile_comparison hx hu).2, (profile_comparison hu hx).2, mul_comm (Real.sinh u)]
  tauto

end LinIsing.UISDC
