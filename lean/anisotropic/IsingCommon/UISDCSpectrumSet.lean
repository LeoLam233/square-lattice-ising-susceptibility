import IsingCommon.UISDCWholeSpectrum
import IsingCommon.UISDCLineRegular

/-! The spectrum of the actual coupling line as a closed spectral band. -/
noncomputable section
namespace LinIsing.UISDC.SliceSpectrum
open Set Filter Real Function Lines Profiles Targets WholeSpectrum
open scoped Topology ComplexConjugate

def locus (r : ℝ) : Set ℂ := slice r ⁻¹' spectrum

def equation (r : ℝ) (ab : ℝ×ℝ) (u : ℂ) : ℂ :=
  A (slice r u) - S (slice r u) * (ab.1:ℂ) - T (slice r u) * (ab.2:ℂ)

theorem equation_eq_zero (r : ℝ) (ab : ℝ×ℝ) (u : ℂ) :
    equation r ab u=0 ↔ RegularFace.represents (slice r u) ab.1 ab.2 := by
  unfold equation RegularFace.represents
  constructor <;> intro h <;> linear_combination h

theorem locus_isClosed (r : ℝ) : IsClosed (locus r) :=
  Frontier.spectrum_isClosed.preimage (by unfold slice; fun_prop)

theorem equation_continuous (r : ℝ) :
    Continuous (fun (x : (ℝ × ℝ) × ℂ) => equation r x.1 x.2) := by
  simp only [equation,A,S,T,slice_z,slice_w]
  fun_prop

theorem equation_differentiable (r : ℝ) (ab : ℝ×ℝ) :
    Differentiable ℂ (equation r ab) := by
  unfold equation A S T
  simp only [slice_z,slice_w]
  fun_prop

@[simp] theorem equation_zero (r : ℝ) (ab : ℝ×ℝ) : equation r ab 0=1 := by
  simp [equation,A,S,T]

private theorem absolute_profile {f : ℝ→ℝ} (hm : StrictMono f) (hz : f 0=0)
    (hn : ∀ v, f (-v) = -f v) (v : ℝ) : f |v| = |f v| := by
  rcases le_total 0 v with hv|hv
  · rw [abs_of_nonneg hv,abs_of_nonneg (hz ▸ hm.monotone hv)]
  · rw [abs_of_nonpos hv,hn,abs_of_nonpos (hz ▸ hm.monotone hv)]

theorem band (r : ℝ) (hr : 0<r) (t : ℂ) :
    t∈locus r ↔ min |signedP r t.im| |signedQ r t.im| ≤ |t.re| ∧
      |t.re| ≤ max |signedP r t.im| |signedQ r t.im| := by
  obtain ⟨hm,hs⟩ := profileP_bijection hr
  obtain ⟨qm,qs⟩ := profileQ_bijection hr
  have h₁ : threshold t.re (r*t.re) = profileP r |t.re| := by
    simp [threshold, profileP, abs_mul, abs_of_pos hr, Real.cosh_abs]
  have h₂ : threshold (r*t.re) t.re = profileQ r |t.re| := by
    unfold threshold profileQ
    rw [show r*|t.re| = |r*t.re| by rw [abs_mul,abs_of_pos hr],Real.cosh_abs]
  have pval : profileP r |signedP r t.im|=|cos t.im| := by
    rw [absolute_profile hm (by simp [profileP]) (by intro v;simp [profileP])]
    exact congrArg abs (rightInverse_invFun hs _)
  have qval : profileQ r |signedQ r t.im|=|cos (r*t.im)| := by
    rw [absolute_profile qm (by simp [profileQ]) (by intro v;simp [profileQ])]
    exact congrArg abs (rightInverse_invFun qs _)
  have hpos₁ : 0<F₁ (slice r t) ↔ |t.re| < |signedP r t.im| := by
    change 0<factor (z (slice r t)).re (w (slice r t)).re (z (slice r t)).im ↔ _
    rw [slice_z,slice_w,Complex.re_ofReal_mul,factor_pos,h₁,←pval,hm.lt_iff_lt]
  have hneg₁ : F₁ (slice r t)<0 ↔ |signedP r t.im| < |t.re| := by
    change factor (z (slice r t)).re (w (slice r t)).re (z (slice r t)).im<0 ↔ _
    rw [slice_z,slice_w,Complex.re_ofReal_mul,factor_neg,h₁,←pval,hm.lt_iff_lt]
  have hpos₂ : 0<F₂ (slice r t) ↔ |t.re| < |signedQ r t.im| := by
    change 0<factor (w (slice r t)).re (z (slice r t)).re (w (slice r t)).im ↔ _
    rw [slice_z,slice_w,Complex.re_ofReal_mul,Complex.im_ofReal_mul,factor_pos,h₂,←qval,qm.lt_iff_lt]
  have hneg₂ : F₂ (slice r t)<0 ↔ |signedQ r t.im| < |t.re| := by
    change factor (w (slice r t)).re (z (slice r t)).re (w (slice r t)).im<0 ↔ _
    rw [slice_z,slice_w,Complex.re_ofReal_mul,Complex.im_ofReal_mul,factor_neg,h₂,←qval,qm.lt_iff_lt]
  change slice r t∈spectrum ↔ _
  rw [spectrum_iff_nonpositive,←not_lt,mul_pos_iff,hpos₁,hpos₂,hneg₁,hneg₂,min_le_iff,le_max_iff]
  constructor
  · intro h
    exact ⟨by by_contra! hn; exact h (Or.inl hn),by by_contra! hn; exact h (Or.inr hn)⟩
  · rintro ⟨hh,hl⟩ (h|h)
    · rcases hh with e|e <;> linarith [h.1,h.2]
    · rcases hl with e|e <;> linarith [h.1,h.2]

theorem slab {r : ℝ} (hr : 0<r) {t : ℂ} (ht : t∈locus r) : |t.re|≤critical r := by
  have h := ((band r hr t).mp ht).2
  rw [←low_profile_absolute hr t.im] at h
  exact h.trans (low_profile_bounds hr _).2

theorem imaginary (r b : ℝ) :
    (b:ℂ)*Complex.I ∈ locus r ↔ Real.cos b * Real.cos (r*b)=0 := by
  change slice r _∈spectrum ↔ _
  rw [spectrum_iff_nonpositive]
  simp [F₁,F₂,←mul_pow]

theorem symmetries (r : ℝ) (t : ℂ) :
    (-t∈locus r ↔ t∈locus r) ∧ (conj t∈locus r ↔ t∈locus r) := by
  change (slice r (-t)∈spectrum ↔ _) ∧ (slice r (conj t)∈spectrum ↔ _)
  change (slice r (-t)∈spectrum ↔ slice r t∈spectrum) ∧
    (slice r (conj t)∈spectrum ↔ slice r t∈spectrum)
  simp [spectrum_iff_nonpositive,F₁,F₂]

theorem reciprocal {r : ℝ} (hr : r≠0) (t : ℂ) :
    (r:ℂ)*t∈locus r⁻¹ ↔ t∈locus r := by
  have he : slice r⁻¹ ((r:ℂ)*t)=(slice r t).swap := by
    ext1 <;> simp [slice,hr]
  change slice r⁻¹ _ ∈ spectrum ↔ slice r t∈spectrum
  rw [he,swap_spectral]

end LinIsing.UISDC.SliceSpectrum
