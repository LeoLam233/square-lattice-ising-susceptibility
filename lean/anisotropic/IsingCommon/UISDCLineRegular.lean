import IsingCommon.UISDCLineBoundary
import IsingCommon.UISDCManuscriptFaces

/-! On the actual high/low boundary, simple signed profile values give
exactly one zero of the original unsquared spectral endpoint factors. -/
noncomputable section
namespace LinIsing.UISDC.Lines
open Set Filter Function Real Targets Profiles RegularFace
open scoped Topology

private theorem map_abs {f : ℝ→ℝ} (hm : StrictMono f) (hz : f 0=0)
    (hn : ∀ x,f (-x)= -f x) (x : ℝ) : f |x|=|f x| := by
  rcases le_total 0 x with h|h
  · rw [abs_of_nonneg h,abs_of_nonneg (hz ▸ hm.monotone h)]
  · rw [abs_of_nonpos h,hn,abs_of_nonpos (hz ▸ hm.monotone h)]

private theorem inv_absolute {f : ℝ→ℝ} (hm : StrictMono f) (hs : Surjective f)
    (hz : f 0=0) (hn : ∀ x,f (-x)= -f x) (y : ℝ) :
    invFun f |y|=|invFun f y| := by
  apply hm.injective
  rw [rightInverse_invFun hs,map_abs hm hz hn,rightInverse_invFun hs]

theorem low_profile_absolute {r : ℝ} (hr : 0<r) (b : ℝ) :
    lowProfile r b=max |signedP r b| |signedQ r b| := by
  obtain ⟨hm,hs⟩ := profileP_bijection hr
  obtain ⟨qm,qs⟩ := profileQ_bijection hr
  unfold lowProfile signedP signedQ
  rw [inv_absolute hm hs (by simp [profileP]) (by intro x;simp [profileP]),
    inv_absolute qm qs (by simp [profileQ]) (by intro x;simp [profileQ])]

private theorem square_zero_axis (x u b : ℝ) :
    (cosh u^2*cos b^2-cosh x^2*sinh u^2=0) ↔ |cosh x*tanh u|=|cos b| := by
  rw [←sq_eq_sq₀ (abs_nonneg (cosh x*tanh u)) (abs_nonneg (cos b)),sq_abs,sq_abs,tanh_eq_sinh_div_cosh]
  have hc := (cosh_pos u).ne'
  field_simp
  constructor <;> intro h <;> linear_combination -h

theorem actual_slice_factors {r : ℝ} (hr : 0<r) (t : ℂ) :
    (F₁ (slice r t)=0 ↔ |t.re|=|signedP r t.im|) ∧
    (F₂ (slice r t)=0 ↔ |t.re|=|signedQ r t.im|) := by
  obtain ⟨hm,hs⟩ := profileP_bijection hr
  obtain ⟨qm,qs⟩ := profileQ_bijection hr
  have P := map_abs hm (by simp [profileP]) (by intro x;simp [profileP])
  have Q := map_abs qm (by simp [profileQ]) (by intro x;simp [profileQ])
  simp only [F₁,F₂,slice_z,slice_w,Complex.re_ofReal_mul,Complex.im_ofReal_mul,square_zero_axis]
  constructor
  · change |profileP r t.re|=|cos t.im| ↔ |t.re|=|signedP r t.im|
    rw [←hm.injective.eq_iff (a:=|t.re|) (b:=|signedP r t.im|),P,P,signedP,rightInverse_invFun hs]
  · change |profileQ r t.re|=|cos (r*t.im)| ↔ |t.re|=|signedQ r t.im|
    rw [←qm.injective.eq_iff (a:=|t.re|) (b:=|signedQ r t.im|),Q,Q,signedQ,rightInverse_invFun qs]

private theorem absolute_distinct {r b : ℝ} (h : contact r b≠0) :
    |signedP r b| ≠ |signedQ r b| := by
  intro eq
  have hs := congrArg (fun a : ℝ=>a^2) eq
  simp only [sq_abs] at hs
  exact h (sub_eq_zero.mpr hs)

theorem regular_off_contacts {r : ℝ} (hr : 0<r) {phase : Phase} {t : ℂ}
    (ht : t∈frontier (sliceRegion phase r)) (hne : contact r t.im≠0)
    (htip : phase=.high → |t.im|≠height r) : regularPoint (slice r t) := by
  obtain ⟨h₁,h₂⟩ := actual_slice_factors hr t
  have hdiff := absolute_distinct hne
  have hselect : t.re≠0 ∧ (|t.re|=|signedP r t.im| ∨ |t.re|=|signedQ r t.im|) := by
    cases phase with
    | high =>
      obtain ⟨hb,ha⟩ := (high_slice_frontier hr t).mp ht
      have hH := high_interior_positive hr (lt_of_le_of_ne hb (htip rfl))
      have hx : t.re≠0 := abs_pos.mp (ha.trans_gt hH)
      have hm := lt_min_iff.mp hH
      refine ⟨hx,?_⟩
      rw [abs_of_pos hm.1,abs_of_pos hm.2]
      rcases le_total (signedP r t.im) (signedQ r t.im) with h|h
      · exact Or.inl (ha.trans (min_eq_left h))
      · exact Or.inr (ha.trans (min_eq_right h))
    | low =>
      have hb := ((low_slice_frontier hr t).mp ht).trans (low_profile_absolute hr t.im)
      have hx₀ : 0≤t.re := hb.symm ▸ (abs_nonneg _).trans (le_max_left _ _)
      have hx : t.re≠0 := by
        intro hz
        have ha := (le_max_left |signedP r t.im| |signedQ r t.im|).trans (hb.symm.le.trans hz.le)
        have hq := (le_max_right |signedP r t.im| |signedQ r t.im|).trans (hb.symm.le.trans hz.le)
        exact hdiff ((ha.antisymm (abs_nonneg _)).trans (hq.antisymm (abs_nonneg _)).symm)
      refine ⟨hx,?_⟩
      rw [abs_of_nonneg hx₀]
      rcases le_total |signedP r t.im| |signedQ r t.im| with h|h
      · exact Or.inr (hb.trans (max_eq_right h))
      · exact Or.inl (hb.trans (max_eq_left h))
  obtain ⟨hx,hx'⟩ := hselect
  refine ⟨by simpa only [slice_z] using hx,by simpa only [slice_w,Complex.re_ofReal_mul] using mul_ne_zero hr.ne' hx,?_⟩
  rcases hx' with hs|hs
  · exact Or.inl ⟨h₁.mpr hs,fun hc=>hdiff (hs.symm.trans (h₂.mp hc))⟩
  · exact Or.inr ⟨h₂.mpr hs,fun hc=>hdiff ((h₁.mp hc).symm.trans hs)⟩

end LinIsing.UISDC.Lines
