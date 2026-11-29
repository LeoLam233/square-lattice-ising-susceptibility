import IsingCommon.UISDCMainTargets

/-! Signed profiles of every finite positive-ratio temperature line (583–617).
Their inverses in the explicit pulling-back formulas are actual order inverses. -/
noncomputable section
namespace LinIsing.UISDC.Profiles
open Set Function
open Targets

def profile (a b x : ℝ) : ℝ := Real.cosh (a*x) * Real.tanh (b*x)

private theorem linear_hasDerivAt (a x : ℝ) :
    HasDerivAt (fun x : ℝ => a*x) a x := by
  simpa using (hasDerivAt_id x).const_mul a

theorem tanh_hasDerivAt (x : ℝ) :
    HasDerivAt Real.tanh (1/(Real.cosh x)^2) x := by
  have ht := (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) (Real.cosh_pos x).ne'
  have he : Real.cosh x * Real.cosh x - Real.sinh x * Real.sinh x = 1 := by
    nlinarith [Real.cosh_sq x]
  simpa [← Real.tanh_eq_sinh_div_cosh, he, Pi.div_def] using ht

theorem tanh_strictMono : StrictMono Real.tanh := strictMono_of_deriv_pos fun x => by
  rw [(tanh_hasDerivAt x).deriv]
  exact div_pos zero_lt_one (pow_pos (Real.cosh_pos _) _)

theorem profile_hasDerivAt (a b x : ℝ) :
    HasDerivAt (profile a b) (a*Real.sinh (a*x)*Real.tanh (b*x) +
      b*Real.cosh (a*x)/(Real.cosh (b*x))^2) x := by
  have h := ((Real.hasDerivAt_cosh (a*x)).comp x (linear_hasDerivAt a x)).mul
    ((tanh_hasDerivAt (b*x)).comp x (linear_hasDerivAt b x))
  convert h using 1
  · rfl
  · change _ = Real.sinh (a*x)*a*Real.tanh (b*x) + Real.cosh (a*x)*(1 / Real.cosh (b*x)^2*b)
    ring

theorem profile_deriv_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x : ℝ) :
    0 < deriv (profile a b) x := by
  rw [(profile_hasDerivAt a b x).deriv]
  have hs : 0 ≤ Real.sinh (a*x) * Real.tanh (b*x) := by
    rcases le_total 0 x with hx | hx
    · exact mul_nonneg (Real.sinh_nonneg_iff.mpr (mul_nonneg ha.le hx))
        (by simpa only [Real.tanh_zero] using tanh_strictMono.monotone (mul_nonneg hb.le hx))
    · exact mul_nonneg_of_nonpos_of_nonpos (Real.sinh_nonpos_iff.mpr (mul_nonpos_of_nonneg_of_nonpos ha.le hx))
        (by simpa only [Real.tanh_zero] using tanh_strictMono.monotone (mul_nonpos_of_nonneg_of_nonpos hb.le hx))
  rw [mul_assoc]
  exact add_pos_of_nonneg_of_pos (mul_nonneg ha.le hs)
    (div_pos (mul_pos hb (Real.cosh_pos _)) (pow_pos (Real.cosh_pos _) _))

theorem profile_strictMono {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    StrictMono (profile a b) := strictMono_of_deriv_pos (profile_deriv_pos ha hb)

@[simp] theorem profile_neg (a b x : ℝ) : profile a b (-x) = -profile a b x := by
  simp [profile]

@[simp] theorem profile_zero (a b : ℝ) : profile a b 0 = 0 := by simp [profile]

theorem profile_surjective {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Surjective (profile a b) := by
  intro y
  let c := Real.tanh b
  have hc : 0 < c := by simpa only [Real.tanh_zero] using tanh_strictMono hb
  let R := max 1 (|y|/(a*c))
  have hR : 1 ≤ R := le_max_left _ _
  have hR0 : 0 ≤ R := zero_le_one.trans hR
  have hcosh : a*R ≤ Real.cosh (a*R) :=
    ((Real.self_le_sinh_iff).2 (mul_nonneg ha.le hR0)).trans (Real.sinh_lt_cosh _).le
  have htan : c ≤ Real.tanh (b*R) := tanh_strictMono.monotone (by nlinarith)
  have hbound : |y| ≤ profile a b R := by
    have hy := (div_le_iff₀ (mul_pos ha hc)).mp (le_max_right 1 (|y|/(a*c)))
    calc
      |y| ≤ (a*R)*c := by linarith only [show |y| ≤ R*(a*c) from hy, show R*(a*c) = a*R*c by ring]
      _ ≤ _ := mul_le_mul hcosh htan hc.le (Real.cosh_pos _).le
  have hleft : profile a b (-R) ≤ y := by rw [profile_neg]; linarith [neg_abs_le y]
  obtain ⟨x, _, hx⟩ := intermediate_value_Icc (neg_le_self hR0)
    (f := profile a b) (fun x _ => (profile_hasDerivAt a b x).continuousAt.continuousWithinAt)
    ⟨hleft, (le_abs_self y).trans hbound⟩
  exact ⟨x,hx⟩

theorem profileP_bijection {ratio : ℝ} (h : 0 < ratio) :
    StrictMono (profileP ratio) ∧ Surjective (profileP ratio) := by
  have e : profileP ratio = profile 1 ratio := by funext x; simp [profile, profileP]
  rw [e]
  exact ⟨profile_strictMono zero_lt_one h, profile_surjective zero_lt_one h⟩

theorem profileQ_bijection {ratio : ℝ} (h : 0 < ratio) :
    StrictMono (profileQ ratio) ∧ Surjective (profileQ ratio) := by
  have e : profileQ ratio = profile ratio 1 := by funext x; simp [profile, profileQ]
  rw [e]
  exact ⟨profile_strictMono h zero_lt_one, profile_surjective h zero_lt_one⟩

private theorem lt_inv {f : ℝ → ℝ} (hf : StrictMono f) (hs : Surjective f) (x y : ℝ) :
    x < invFun f y ↔ f x < y := by rw [← hf.lt_iff_lt, rightInverse_invFun hs y]

private theorem inv_lt {f : ℝ → ℝ} (hf : StrictMono f) (hs : Surjective f) (x y : ℝ) :
    invFun f y < x ↔ y < f x := by rw [← hf.lt_iff_lt, rightInverse_invFun hs y]

private theorem height_iff {r : ℝ} (hr : 0 < r) (y : ℝ) :
    |y| < Real.pi/2 ∧ |r*y| < Real.pi/2 ↔ |y| < Real.pi/(2*max 1 r) := by
  rw [abs_mul, abs_of_pos hr, lt_div_iff₀ (mul_pos zero_lt_two (lt_max_of_lt_left zero_lt_one))]
  rcases le_total r 1 with h | h
  · rw [max_eq_left h, mul_one]
    constructor
    · rintro ⟨h₁,_⟩; linarith
    · intro h₁
      constructor
      · linarith
      · nlinarith [mul_le_mul_of_nonneg_right h (abs_nonneg y)]
  · rw [max_eq_right h]
    constructor
    · rintro ⟨_,h₂⟩; linarith
    · intro h₂
      constructor
      · nlinarith [mul_le_mul_of_nonneg_right h (abs_nonneg y)]
      · linarith

/-- The two explicit inverse-profile regions in the manuscript coincide
with the exact pullbacks of the two joint domains, for each positive real ratio. -/
theorem exact_pullbacks {r : ℝ} (hr : 0 < r) (phase : Phase) :
    slice r ⁻¹' phaseDomain phase = sliceRegion phase r := by
  have ⟨pMono,pOnto⟩ := profileP_bijection hr
  have ⟨qMono,qOnto⟩ := profileQ_bijection hr
  ext t
  cases phase with
  | high =>
    change slice r t ∈ domainH ↔ _
    simp only [domainH, Set.mem_ofPred_eq, slice_z, slice_w, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero, sliceRegion, lt_min_iff,
      lt_inv pMono pOnto, lt_inv qMono qOnto, profileP, profileQ, abs_mul, abs_of_pos hr, Real.cosh_abs]
    have hh := height_iff hr t.im
    rw [abs_mul, abs_of_pos hr] at hh
    have hsub : Real.cosh (r*|t.re|) = Real.cosh (r*t.re) := by
      rw [← Real.cosh_abs (r*t.re), abs_mul, abs_of_pos hr]
    rw [hsub]
    tauto
  | low =>
    change slice r t ∈ domainL ↔ _
    simp only [domainL, Set.mem_ofPred_eq, slice_z, slice_w, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero, sliceRegion, max_lt_iff,
      inv_lt pMono pOnto, inv_lt qMono qOnto]
    constructor
    · exact fun h => h.2.2
    · intro h
      have hx : 0 < t.re := pMono.lt_iff_lt.mp (calc
        profileP r 0 = 0 := by simp [profileP]
        _ ≤ |Real.cos t.im| := abs_nonneg _
        _ < _ := h.1)
      exact ⟨hx, mul_pos hr hx, h⟩

end LinIsing.UISDC.Profiles
