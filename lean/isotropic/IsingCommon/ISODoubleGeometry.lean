import IsingCommon.ISOSlitRoot
import IsingCommon.ISOTotalAngle

/-! The genuine common double circle for real E>2, ISO 187–199.
A single inner radius puts all physical poles strictly inside, even
throughout the deformation of the other circle to the unit circle. -/
namespace LinIsing.ISO

noncomputable section
open Set Filter
open scoped Topology BigOperators

def spectralTrace (w : ℂ) : ℂ := (w+w⁻¹)/2

def siteCirclePoint (ρ θ : ℝ) : ℂ := (ρ:ℂ)*anglePoint (θ:ℂ)

theorem norm_siteCirclePoint {ρ : ℝ} (hρ : 0≤ρ) (θ : ℝ) : ‖siteCirclePoint ρ θ‖=ρ := by
  simp [siteCirclePoint,anglePoint,Complex.norm_exp,abs_of_nonneg hρ]

theorem real_double_radius {E : ℝ} (hE : 2<E) :
    ∃ ρ : ℝ, 0<ρ ∧ ρ<1 ∧ ρ+ρ⁻¹<E := by
  refine ⟨2/E,by positivity,(div_lt_one (by linarith)).mpr hE,?_⟩
  have hh : 2/E<1 := (div_lt_one (by linarith)).mpr hE
  rw [inv_div]
  linarith

theorem reciprocal_radial_monotone {ρ t : ℝ} (hρ : 0<ρ) (hρt : ρ≤t) (ht : t≤1) :
    t+t⁻¹ ≤ ρ+ρ⁻¹ := by
  have ht0 := hρ.trans_le hρt
  have hρ1 := hρt.trans ht
  have hprod : ρ*t≤1 := (mul_le_of_le_one_right hρ.le ht).trans hρ1
  have hfactor := mul_nonneg (sub_nonneg.mpr hρt) (sub_nonneg.mpr hprod)
  field_simp [hρ.ne',ht0.ne']
  nlinarith

theorem trace_norm_annulus {ρ : ℝ} (hρ : 0<ρ) {w : ℂ} (hw : ρ≤‖w‖) (h1 : ‖w‖≤1) :
    ‖spectralTrace w‖ ≤ (ρ+ρ⁻¹)/2 := by
  unfold spectralTrace
  rw [norm_div,Complex.norm_ofNat]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  exact (norm_add_le _ _).trans ((by rw [norm_inv]; exact reciprocal_radial_monotone hρ hw h1))

theorem real_circle_root {E ρ : ℝ} (hρ : 0<ρ) (h1 : ρ<1) (hE : ρ+ρ⁻¹<E)
    {w : ℂ} (hwρ : ρ≤‖w‖) (hw1 : ‖w‖≤1) :
    offSegment ((E:ℂ)-spectralTrace w) ∧ ‖diskRoot ((E:ℂ)-spectralTrace w)‖<ρ := by
  let W := (E:ℂ)-spectralTrace w
  have htrace := trace_norm_annulus hρ hwρ hw1
  have hW : (ρ+ρ⁻¹)/2<W.re := by
    change _<((E:ℂ)-spectralTrace w).re
    rw [Complex.sub_re,Complex.ofReal_re]
    linarith [Complex.re_le_norm (spectralTrace w)]
  have hR : 1≤(ρ+ρ⁻¹)/2 := by
    have h := reciprocal_radial_monotone (t:=1) hρ h1.le le_rfl
    simp only [inv_one] at h
    linarith
  have hoff : offSegment W := Or.inr (lt_of_lt_of_le (hR.trans_lt hW) (le_abs_self _))
  refine ⟨hoff,?_⟩
  let u := diskRoot W
  obtain ⟨hs,hu⟩ := diskRoot_spec hoff
  by_contra! bad
  have hT : spectralTrace u=W := by dsimp [spectralTrace]; rw [dispersion_sum hs]; ring
  have hbound := trace_norm_annulus hρ bad hu.le
  rw [hT] at hbound
  linarith [Complex.re_le_norm W]

theorem real_double_gap {E ρ : ℝ} (hρ : 0<ρ) (h1 : ρ≤1) (hE : ρ+ρ⁻¹<E) {v w : ℂ}
    (hv : ‖v‖=ρ) (hw : ‖w‖=ρ) : (E:ℂ)-spectralTrace v-spectralTrace w≠0 := by
  have htv := trace_norm_annulus hρ hv.ge (hv.le.trans h1)
  have htw := trace_norm_annulus hρ hw.ge (hw.le.trans h1)
  intro h
  have he : (E:ℂ)=spectralTrace v+spectralTrace w := by linear_combination h
  have hab : ‖(E:ℂ)‖≤(ρ+ρ⁻¹)/2+(ρ+ρ⁻¹)/2 := by
    rw [he]; exact (norm_add_le _ _).trans (add_le_add htv htw)
  have hEp : 0<E := (add_pos hρ (inv_pos.mpr hρ)).trans hE
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hEp] at hab
  linarith

end
end LinIsing.ISO
