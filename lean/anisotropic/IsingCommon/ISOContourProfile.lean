import IsingCommon.ISOContourEndpoint
import IsingCommon.ISOContourConcavity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! The original real graph on its complete fundamental interval.
The max-formula equals r inside and the printed linear ramps outside,
with equal endpoint values at −π and π (ISO 246–249). -/
namespace LinIsing.ISO

noncomputable section
open Set Metric Filter Complex
open scoped Topology BigOperators

def contourProfile (x r : ℝ) : ℝ :=
  let b := endpointAngle x
  r-Real.pi/(Real.pi-b)*(max (r-b) 0-max (-r-b) 0)

theorem endpointAngle_range {x : ℝ} (hx : 0<x) (h2 : x<2) : 0<endpointAngle x ∧ endpointAngle x<Real.pi :=
  ⟨Real.arccos_pos.mpr (by linarith),Real.arccos_lt_pi.mpr (by linarith)⟩

theorem contourProfile_inner {x r : ℝ} (hr : |r|≤endpointAngle x) : contourProfile x r=r := by
  obtain ⟨h1,h2⟩ := abs_le.mp hr
  simp [contourProfile,max_eq_right (sub_nonpos.mpr h2),max_eq_right (by linarith : -r-endpointAngle x≤0)]

theorem contourProfile_odd (x r : ℝ) : contourProfile x (-r)= -contourProfile x r := by
  simp only [contourProfile,neg_neg]
  ring

theorem contourProfile_right {x r : ℝ} (hx : 0<x) (h2 : x<2) (hr : endpointAngle x≤r) :
    contourProfile x r=endpointAngle x*(Real.pi-r)/(Real.pi-endpointAngle x) := by
  have hb := endpointAngle_range hx h2
  simp only [contourProfile,max_eq_left (sub_nonneg.mpr hr),max_eq_right (by linarith : -r-endpointAngle x≤0),sub_zero]
  field_simp [(sub_pos.mpr hb.2).ne']
  ring

theorem contourProfile_circle_endpoints {x : ℝ} (hx : 0<x) (h2 : x<2) :
    contourProfile x (-Real.pi)=0 ∧ contourProfile x Real.pi=0 := by
  have h : contourProfile x Real.pi=0 := by rw [contourProfile_right hx h2 (endpointAngle_range hx h2).2.le]; simp
  simp [contourProfile_odd,h]

theorem contourProfile_joint_continuousAt {x r : ℝ} (hx : 0<x) (h2 : x<2) :
    ContinuousAt (fun t : ℝ × ℝ => contourProfile t.1 t.2) (x,r) := by
  have h : Real.pi-endpointAngle x≠0 := (sub_pos.mpr (endpointAngle_range hx h2).2).ne'
  unfold contourProfile endpointAngle at *
  fun_prop (disch := exact h)

theorem contourProfile_abs_le {x r : ℝ} (hx : 0<x) (h2 : x<2) (hr : |r|≤Real.pi) :
    |contourProfile x r|≤endpointAngle x := by
  have hb := endpointAngle_range hx h2
  have hau (t : ℝ) (ht : endpointAngle x≤t) (htp : t≤Real.pi) : |contourProfile x t|≤endpointAngle x := by
    rw [contourProfile_right hx h2 ht,abs_of_nonneg (div_nonneg (mul_nonneg hb.1.le (sub_nonneg.mpr htp)) (sub_pos.mpr hb.2).le)]
    apply (div_le_iff₀ (sub_pos.mpr hb.2)).mpr
    exact mul_le_mul_of_nonneg_left (by linarith) hb.1.le
  by_cases hi : |r|≤endpointAngle x
  · rw [contourProfile_inner hi]; exact hi
  rcases le_or_gt 0 r with h|h
  · exact hau r (by rw [abs_of_nonneg h] at hi; linarith) (le_trans (le_abs_self _) hr)
  · have hi' := hau (-r) (by rw [abs_of_neg h] at hi; linarith) (by rw [←abs_of_neg h]; exact hr)
    rwa [contourProfile_odd,abs_neg] at hi'

def deformedAngle (x r c v : ℝ) : ℂ := (r:ℂ)+((v*(contourProfile x r-c):ℝ):ℂ)*I

def deformedSpectral (x y r c v : ℝ) : ℂ := ((x:ℂ)+(y:ℂ)*I)-cos (deformedAngle x r c v)

theorem deformedSpectral_im (x y r c v : ℝ) :
    (deformedSpectral x y r c v).im=y+Real.sin r*Real.sinh (v*(contourProfile x r-c)) := by
  unfold deformedSpectral deformedAngle
  rw [Complex.cos_add_mul_I]
  simp only [Complex.sub_im,Complex.add_im,Complex.ofReal_im,Complex.ofReal_re,Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,Complex.cos_ofReal_im,Complex.sin_ofReal_im,Complex.sinh_ofReal_re,Complex.cosh_ofReal_im,Complex.sin_ofReal_re]
  ring

theorem endpoint_im_lower {x y r c v a : ℝ} (hv : 0≤v) (ha : 0<a)
    (hg : a≤Real.sin r*(contourProfile x r-c)) :
    y+a*v≤(deformedSpectral x y r c v).im := by
  rw [deformedSpectral_im]
  apply add_le_add le_rfl
  let d := contourProfile x r-c
  have hd : 0<Real.sin r*d := ha.trans_le hg
  calc
    a*v ≤ (Real.sin r*d)*v := mul_le_mul_of_nonneg_right hg hv
    _ = Real.sin r*(v*d) := by ring
    _ ≤ _ := by
      rcases mul_pos_iff.mp hd with ⟨hf,hh⟩|⟨hf,hh⟩
      · exact mul_le_mul_of_nonneg_left (Real.self_le_sinh_iff.mpr (mul_nonneg hv hh.le)) hf.le
      · exact mul_le_mul_of_nonpos_left (Real.sinh_le_self_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hv hh.le)) hf.le

theorem endpoint_profile_product {x c : ℝ} (hx : 0<x) (h2 : x<2) (hc : |c|<endpointAngle x) (e : Sign) :
    let r := (if e=.plus then endpointAngle x else -endpointAngle x)
    0<Real.sin r*(contourProfile x r-c) := by
  have hb := endpointAngle_range hx h2
  have hs := Real.sin_pos_of_pos_of_lt_pi hb.1 hb.2
  have hc' := abs_lt.mp hc
  cases e with
  | plus =>
    simp only [ite_true]
    rw [contourProfile_inner (by rw [abs_of_pos hb.1])]
    exact mul_pos hs (by linarith [hc'.2])
  | minus =>
    simp only [reduceCtorEq,ite_false,Real.sin_neg]
    rw [contourProfile_inner (by rw [abs_neg,abs_of_pos hb.1])]
    exact mul_pos_of_neg_of_neg (neg_neg_of_pos hs) (by linarith [hc'.1])

end
end LinIsing.ISO
