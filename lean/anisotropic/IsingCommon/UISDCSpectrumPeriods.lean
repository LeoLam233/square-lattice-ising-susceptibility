import IsingCommon.UISDCSpectrumSet
import IsingCommon.UISDCSpectrumCosineArithmetic

/-! Translation periods of the actual spectrum. -/
noncomputable section
namespace LinIsing.UISDC.SliceSpectrum
open Set Filter Real WholeSpectrum
open scoped Topology

def TranslationPeriod (r : ℝ) (d : ℂ) : Prop := ∀ t : ℂ, t+d∈locus r ↔ t∈locus r

def ImaginarySpectralPeriod (r b : ℝ) : Prop := TranslationPeriod r ((b:ℂ)*Complex.I)

theorem rational_period {r : ℝ} (m s : ℕ) (h : r*(s:ℝ)=m) :
    TranslationPeriod r ((((s:ℝ)*Real.pi:ℝ):ℂ)*Complex.I) := by
  intro t
  have hc : (r:ℂ)*(s:ℂ)=(m:ℂ) := by exact_mod_cast h
  have he : slice r (t+(((s:ℝ)*Real.pi:ℝ):ℂ)*Complex.I) =
      translated (s:ℤ) (m:ℤ) (slice r t) := by
    ext1 <;> dsimp [slice,translated] <;> push_cast
    · ring
    · linear_combination (Real.pi:ℂ)*Complex.I/2 * hc
  change slice r _∈spectrum ↔ slice r t∈spectrum
  rw [he,translated_spectrum]

/-- Exchange the axes without identifying a susceptibility period. -/
theorem ImaginarySpectralPeriod.axis_exchange {lam t : ℝ} (hlam : lam≠0)
    (hp : ImaginarySpectralPeriod lam t) : ImaginarySpectralPeriod (lam⁻¹) (lam*t) := by
  intro z
  let w : ℂ := ((lam⁻¹:ℝ):ℂ)*z
  have hw : (lam:ℂ)*w=z := by
    dsimp only [w]
    rw [Complex.ofReal_inv,←mul_assoc,mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hlam),one_mul]
  have hs : (lam:ℂ)*(w+(t:ℂ)*Complex.I)=z+((lam*t:ℝ):ℂ)*Complex.I := by
    rw [mul_add,hw,Complex.ofReal_mul]
    ring
  calc
    _ ↔ (lam:ℂ)*(w+(t:ℂ)*Complex.I)∈locus (lam⁻¹) := by rw [hs]
    _ ↔ w+(t:ℂ)*Complex.I∈locus lam := reciprocal hlam _
    _ ↔ w∈locus lam := hp w
    _ ↔ (lam:ℂ)*w∈locus (lam⁻¹) := (reciprocal hlam _).symm
    _ ↔ z∈locus (lam⁻¹) := by rw [hw]

/-- An irrational-frequency cosine cannot vanish at two arguments separated
by pi. This is the finite arithmetic core of the no-period argument. -/
theorem irrational_cos_pair_not_both_zero {lam : ℝ} (hlam : Irrational lam) (y : ℝ)
    (h0 : Real.cos (lam*y)=0) (h1 : Real.cos (lam*(y+Real.pi))=0) : False := by
  obtain ⟨k,hk⟩ := Real.cos_eq_zero_iff.mp h0
  obtain ⟨l,hl⟩ := Real.cos_eq_zero_iff.mp h1
  have he : lam*Real.pi=((l-k:ℤ):ℝ)*Real.pi := by
    push_cast
    linarith
  have hh : lam=((l-k:ℤ):ℝ) := (mul_right_cancel₀ Real.pi_ne_zero) he
  exact hlam.ne_int (l-k) hh

/-- A period of the union of the two irrationally-spaced axis progressions
must preserve the first progression. Two consecutive test points suffice. -/
theorem ImaginarySpectralPeriod.eq_int_pi {lam t : ℝ} (hlam : Irrational lam)
    (hp : ImaginarySpectralPeriod lam t) : ∃k : ℤ,t=k*Real.pi := by
  have haxis (y : ℝ) (hy : Real.cos y=0) :
      Real.cos (y+t)=0 ∨ Real.cos (lam*(y+t))=0 := by
    have hz : (y:ℂ)*Complex.I∈locus lam :=
      (imaginary lam y).mpr (by rw [hy,zero_mul])
    have ht := (hp ((y:ℂ)*Complex.I)).mpr hz
    have he : (y:ℂ)*Complex.I+(t:ℂ)*Complex.I=((y+t:ℝ):ℂ)*Complex.I := by push_cast; ring
    rw [he,imaginary] at ht
    exact mul_eq_zero.mp ht
  have h0 := haxis (Real.pi/2) Real.cos_pi_div_two
  have h1 := haxis (Real.pi/2+Real.pi) (by rw [Real.cos_add_pi,Real.cos_pi_div_two,neg_zero])
  have ht : Real.cos (Real.pi/2+t)=0 := by
    rcases h0 with h0|h0
    · exact h0
    · rcases h1 with h1|h1
      · have he : Real.pi/2+Real.pi+t=(Real.pi/2+t)+Real.pi := by ring
        rw [he,Real.cos_add_pi] at h1
        exact neg_eq_zero.mp h1
      · exact (irrational_cos_pair_not_both_zero hlam (Real.pi/2+t) h0
          (by convert h1 using 2; ring)).elim
  obtain ⟨k,hk⟩ := Real.cos_eq_zero_iff.mp ht
  exact ⟨k,by linarith⟩

/-- For every irrational positive ratio, the entire spectral set has no
nonzero imaginary period. This does not assert a period for a physical sum. -/
theorem irrational_imaginary_spectral_period_eq_zero {lam t : ℝ}
    (hlam : Irrational lam) (hp : ImaginarySpectralPeriod lam t) : t=0 := by
  obtain ⟨k,hk⟩ := hp.eq_int_pi hlam
  obtain ⟨l,hl⟩ := (hp.axis_exchange hlam.ne_zero).eq_int_pi hlam.inv
  by_cases hk0 : k=0
  · simpa only [hk0,Int.cast_zero,zero_mul] using hk
  have he : lam*(k:ℝ)=(l:ℝ) := by
    apply (mul_right_cancel₀ Real.pi_ne_zero)
    rw [mul_assoc,←hk]
    exact hl
  exact ((hlam.mul_intCast hk0).ne_int l he).elim

/-- The slab forces every complex spectral translation period to be
imaginary. No boundedness assumption on a susceptibility is used. -/
theorem spectral_period_re_zero {lam : ℝ} (hlam : 0 < lam) {period : ℂ}
    (hp : TranslationPeriod lam period) : period.re = 0 := by
  let t0 : ℂ := ((Real.pi/2 : ℝ) : ℂ)*Complex.I
  have ht0 : t0 ∈ locus lam :=
    (imaginary lam (Real.pi/2)).mpr (by rw [Real.cos_pi_div_two, zero_mul])
  have hmem : ∀ n : ℕ, t0 + (n : ℂ)*period ∈ locus lam := by
    intro n
    induction n with
    | zero => simpa using ht0
    | succ n hn =>
      simpa only [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_assoc]
        using (hp (t0+(n : ℂ)*period)).mpr hn
  have hb : ∀ n : ℕ, (n : ℝ)*|period.re| ≤ Lines.critical lam := by
    intro n
    have h := slab hlam (hmem n)
    change |(t0+(n : ℂ)*period).re| ≤ _ at h
    simpa [t0, Complex.mul_re, abs_mul, abs_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n)] using h
  by_contra hn
  have hpos : 0 < |period.re| := abs_pos.mpr hn
  obtain ⟨n, hlarge⟩ := exists_nat_gt
    (Lines.critical lam / |period.re|)
  have := (div_lt_iff₀ hpos).mp hlarge
  linarith [hb n]

theorem irrational_spectrum_no_nonzero_period {lam : ℝ} (hlam : 0 < lam)
    (hirr : Irrational lam) {period : ℂ}
    (hp : TranslationPeriod lam period) : period = 0 := by
  have hre := spectral_period_re_zero hlam hp
  have heq : period = (period.im : ℂ)*Complex.I := by
    apply Complex.ext <;> simp [hre]
  have hip : ImaginarySpectralPeriod lam period.im := by
    intro t
    simpa only [← heq] using hp t
  have him := irrational_imaginary_spectral_period_eq_zero hirr hip
  apply Complex.ext <;> simp [hre, him]


end LinIsing.UISDC.SliceSpectrum
