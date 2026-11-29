import IsingCommon.UISDCFiberLow

/-! The approximants stay on the boundary of the chosen phase, including at
strip tips, crossings, collapsed intervals and the translated low fibers. -/
noncomputable section
namespace LinIsing.UISDC.RegularFace.Fiber
open Set Real Filter
open scoped Topology

theorem high_parameter_on_regular_face {sgn a : ℝ} (hs : sgn= -1 ∨ sgn=1)
    {v : ℝ×ℝ} (hv : v∈regularRealSubcritical) (ha : |a|<1) :
    highFaceParameter sgn (v,a)∈frontier highDomain ∩ {K | regular K} := by
  let J := highFaceParameter sgn (v,a)
  obtain ⟨hx,hu,hy,hw⟩ := highFaceParameter_coordinates sgn (v,a)
  have ha₁ : 0<faceRatio1 v := faceRatio1_pos hv.2.2
  have ha₂ : 0<faceRatio2 v := faceRatio2_pos hv.2.1
  have hb₁ := (faceRatio1_lt_one_iff v).mpr hv.1
  have hb₂ := (faceRatio2_lt_one_iff v).mpr hv.1
  have hcos : |cos J.1.im|=faceRatio1 v := by
    change |cos (highFaceParameter sgn (v,a)).1.im|=_
    rw [hy,cos_sign_mul _ _ hs,cos_arccos (by linarith) hb₁.le,abs_of_pos ha₁]
  have hfirst : F1 J=0 := by
    apply (WholeSpectrum.factor_eq_zero _ _ _).mpr
    show |cos J.1.im|=cosh J.1.re*tanh |J.2.re|
    change |cos (highFaceParameter sgn (v,a)).1.im|=cosh (highFaceParameter sgn (v,a)).1.re*tanh |(highFaceParameter sgn (v,a)).2.re|
    rw [hx,hu];exact hcos
  have hsecond : 0<F2 J := by
    apply (WholeSpectrum.factor_pos _ _ _).mpr
    change cosh (highFaceParameter sgn (v,a)).2.re*tanh |(highFaceParameter sgn (v,a)).1.re|< |cos (highFaceParameter sgn (v,a)).2.im|
    rw [hu,hx,hw]
    exact (cosine_scaled_arccos_gt ha₂.le hb₂ ha).trans_le (le_abs_self _)
  exact ⟨highFaceParameter_frontier hs hv ha,⟨by rw [hx];exact hv.2.1,by rw [hu];exact hv.2.2,Or.inl ⟨hfirst,hsecond.ne'⟩⟩⟩

theorem low_parameter_on_regular_face (k l : ℤ) {sgn τ a : ℝ} (hs : sgn= -1 ∨ sgn=1)
    (hτ : τ= -1 ∨ τ=1) {v : ℝ×ℝ} (hv : v∈positiveRealSubcritical) (ha : |a|<1) :
    lowFaceParameter k l sgn τ (v,a)∈frontier lowDomain ∩ {K | regular K} := by
  let J := lowFaceParameter k l sgn τ (v,a)
  obtain ⟨hx,hu,hy,hw⟩ := lowFaceParameter_coordinates k l sgn τ (v,a)
  have ha₁ : 0<faceRatio1 v := faceRatio1_pos hv.2.2.ne'
  have ha₂ : 0<faceRatio2 v := faceRatio2_pos hv.2.1.ne'
  have hb₁ := (faceRatio1_lt_one_iff v).mpr hv.1
  have hb₂ := (faceRatio2_lt_one_iff v).mpr hv.1
  have hfirst : F1 J=0 := by
    apply (WholeSpectrum.factor_eq_zero _ _ _).mpr
    change |cos (lowFaceParameter k l sgn τ (v,a)).1.im|=cosh (lowFaceParameter k l sgn τ (v,a)).1.re*tanh |(lowFaceParameter k l sgn τ (v,a)).2.re|
    rw [hy,hx,hu]
    exact abs_cos_chart k hs ha₁.le hb₁.le
  have hsecond : F2 J<0 := by
    apply (WholeSpectrum.factor_neg _ _ _).mpr
    change |cos (lowFaceParameter k l sgn τ (v,a)).2.im|<cosh (lowFaceParameter k l sgn τ (v,a)).2.re*tanh |(lowFaceParameter k l sgn τ (v,a)).1.re|
    rw [hw,hx,hu]
    exact cosine_free_chart_strict l hτ ha₂ hb₂ ha
  exact ⟨lowFaceParameter_frontier k l hs hτ hv ha,⟨by rw [hx];exact hv.2.1.ne',by rw [hu];exact hv.2.2.ne',Or.inl ⟨hfirst,hsecond.ne⟩⟩⟩

theorem high_first_density {K : Coupling} (hK : K∈frontier highDomain)
    (he : faceRatio1 (K.1.re,K.2.re)=cos K.1.im) :
    K∈closure (frontier highDomain ∩ {J | regular J}) := by
  obtain ⟨sgn,a,hs,ha,hparam⟩ := high_first_face_parameter_exists (frontier_subset_closure hK) he
  have hv := realProduct_le_one_mem_closure_regular (realProduct_le_one_of_closure_high (frontier_subset_closure hK))
  have hp : ((K.1.re,K.2.re),a)∈closure (regularRealSubcritical ×ˢ Ioo (-1:ℝ) 1) := by
    rw [closure_prod_eq,closure_Ioo (by norm_num : (-1:ℝ)≠1)]
    exact ⟨hv,abs_le.mp ha⟩
  have hm : MapsTo (highFaceParameter sgn) (regularRealSubcritical ×ˢ Ioo (-1:ℝ) 1)
      (frontier highDomain ∩ {J | regular J}) :=
    fun _ q => high_parameter_on_regular_face hs q.1 (abs_lt.mpr q.2)
  simpa only [hparam] using hm.closure (highFaceParameter_continuous sgn) hp

theorem low_first_density {K : Coupling} (hK : K∈frontier lowDomain)
    (he : faceRatio1 (K.1.re,K.2.re)=|cos K.1.im|) :
    K∈closure (frontier lowDomain ∩ {J | regular J}) := by
  obtain ⟨k,l,sgn,τ,a,hs,hτ,ha,hparam⟩ := low_first_face_parameter_exists hK he
  obtain ⟨hx,hu,_,_⟩ := closure_low_bounds (frontier_subset_closure hK)
  have hv := nonnegative_realProduct_mem_closure_positive hx hu (realProduct_le_one_of_frontier_low hK)
  have hp : ((K.1.re,K.2.re),a)∈closure (positiveRealSubcritical ×ˢ Ioo (-1:ℝ) 1) := by
    rw [closure_prod_eq,closure_Ioo (by norm_num : (-1:ℝ)≠1)]
    exact ⟨hv,abs_le.mp ha⟩
  have hm : MapsTo (lowFaceParameter k l sgn τ) (positiveRealSubcritical ×ˢ Ioo (-1:ℝ) 1)
      (frontier lowDomain ∩ {J | regular J}) :=
    fun _ q => low_parameter_on_regular_face k l hs hτ q.1 (abs_lt.mpr q.2)
  simpa only [hparam] using hm.closure (lowFaceParameter_continuous k l sgn τ) hp
end LinIsing.UISDC.RegularFace.Fiber
