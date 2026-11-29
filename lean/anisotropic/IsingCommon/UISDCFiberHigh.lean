import IsingCommon.UISDCFiberParameters

/-! Rectangular angular fibers, including zero radii and all translated
low-temperature periods. Selected original support is recorded declaration by
declaration in state/regular-fiber-reuse.tsv. -/
noncomputable section
namespace LinIsing.UISDC.RegularFace.Fiber
open Set Filter
open scoped Topology
attribute [local fun_prop] DomainTopology.real_tanh_continuous

def highFaceParameter (sgn : ℝ) (q : (ℝ × ℝ) × ℝ) : Coupling :=
  ((q.1.1 : ℂ) + (sgn*Real.arccos (faceRatio1 q.1) : ℝ)*Complex.I,
   (q.1.2 : ℂ) + (q.2*Real.arccos (faceRatio2 q.1) : ℝ)*Complex.I)

@[fun_prop] theorem highFaceParameter_continuous (sgn : ℝ) : Continuous (highFaceParameter sgn) := by
  unfold highFaceParameter
  fun_prop

theorem highFaceParameter_coordinates (sgn : ℝ) (q : (ℝ × ℝ) × ℝ) :
    (highFaceParameter sgn q).1.re = q.1.1 ∧
    (highFaceParameter sgn q).2.re = q.1.2 ∧
    (highFaceParameter sgn q).1.im = sgn*Real.arccos (faceRatio1 q.1) ∧
    (highFaceParameter sgn q).2.im = q.2*Real.arccos (faceRatio2 q.1) := by
  simp [highFaceParameter]

theorem cos_sign_mul (sgn a : ℝ) (hs : sgn = -1 ∨ sgn = 1) :
    Real.cos (sgn*a) = Real.cos a := by rcases hs with h | h <;> simp [h]

theorem highFaceParameter_frontier {sgn : ℝ} (hs : sgn = -1 ∨ sgn = 1)
    {v : ℝ × ℝ} (hv : v ∈ regularRealSubcritical) {a : ℝ} (ha : |a| < 1) :
    highFaceParameter sgn (v,a) ∈ frontier highDomain := by
  have hr₁ := faceRatio1_pos hv.2.2
  have hr₂ := faceRatio2_pos hv.2.1
  have h₁ := (faceRatio1_lt_one_iff v).mpr hv.1
  have h₂ := (faceRatio2_lt_one_iff v).mpr hv.1
  have hsabs : |sgn| = 1 := by rcases hs with h | h <;> simp [h]
  have hcos : Real.cos (sgn * Real.arccos (faceRatio1 v)) = faceRatio1 v := by
    rw [cos_sign_mul _ _ hs,Real.cos_arccos (by linarith) h₁.le]
  have hy : |sgn * Real.arccos (faceRatio1 v)| < Real.pi/2 := by
    rw [abs_mul,hsabs,one_mul,abs_of_nonneg (Real.arccos_nonneg _)]
    exact Real.arccos_lt_pi_div_two.mpr hr₁
  have hvc := cosine_scaled_arccos_gt hr₂.le h₂ ha
  have hvi := scaled_arccos_strip hr₂.le h₂ ha
  rw [highDomain_isOpen.frontier_eq]
  refine ⟨?_,?_⟩
  · apply closure_high_of_nonstrict
    · simpa [highFaceParameter] using hy.le
    · simpa [highFaceParameter] using hvi.le
    · simp only [highFaceParameter,Complex.add_re,Complex.ofReal_re,Complex.mul_re,
        Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,sub_zero,add_zero,
        Complex.add_im,Complex.mul_im,zero_add,mul_one]
      change faceRatio1 v ≤ Real.cos (sgn*Real.arccos (faceRatio1 v))
      rw [hcos]
    · simpa [highFaceParameter,faceRatio2] using hvc.le
  · intro hm
    have he := hm.2.2.1
    simp only [highFaceParameter,Complex.add_re,Complex.ofReal_re,Complex.mul_re,
      Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,sub_zero,add_zero,
      Complex.add_im,Complex.mul_im,zero_add,mul_one] at he
    change faceRatio1 v < Real.cos (sgn*Real.arccos (faceRatio1 v)) at he
    rw [hcos] at he
    exact (lt_irrefl _) he

theorem realProduct_le_one_of_closure_high {K : Coupling} (hK : K ∈ closure highDomain) :
    realProduct (K.1.re,K.2.re) ≤ 1 := by
  have hg := (closure_high_bounds hK).2.2.1
  have hr : faceRatio1 (K.1.re,K.2.re) ≤ 1 := hg.trans (Real.cos_le_one _)
  by_contra h
  have hp : 1 < realProduct (K.1.re,K.2.re) := lt_of_not_ge h
  have he := (raw_profile_low (abs_nonneg K.1.re) (abs_nonneg K.2.re)).mpr hp
  rw [Real.cosh_abs] at he
  exact (not_lt_of_ge hr) he

theorem high_boundary_active_face {K : Coupling} (hK : K ∈ frontier highDomain) :
    faceRatio1 (K.1.re,K.2.re) = Real.cos K.1.im ∨
    faceRatio2 (K.1.re,K.2.re) = Real.cos K.2.im := by
  have hc := frontier_subset_closure hK
  obtain ⟨hy,hv,_,_⟩ := closure_high_bounds hc
  obtain ⟨h₁,h₂⟩ := (closure_high_bounds hc).2.2
  by_contra h
  push Not at h
  have hg₁ := lt_of_le_of_ne h₁ h.1
  have hg₂ := lt_of_le_of_ne h₂ h.2
  have hnonneg (x u : ℝ) : 0 ≤ Real.cosh x * Real.tanh |u| := by
    have ht : 0 ≤ Real.tanh |u| := by
      simpa using Profiles.tanh_strictMono.monotone (abs_nonneg u)
    exact mul_nonneg (Real.cosh_pos x).le ht
  have hy' : |K.1.im| < Real.pi/2 := by
    apply lt_of_le_of_ne hy
    intro he
    have hh : Real.cos K.1.im = 0 := by rw [←Real.cos_abs,he,Real.cos_pi_div_two]
    rw [hh] at hg₁
    exact (not_lt_of_ge (hnonneg _ _)) hg₁
  have hv' : |K.2.im| < Real.pi/2 := by
    apply lt_of_le_of_ne hv
    intro he
    have hh : Real.cos K.2.im = 0 := by rw [←Real.cos_abs,he,Real.cos_pi_div_two]
    rw [hh] at hg₂
    exact (not_lt_of_ge (hnonneg _ _)) hg₂
  rw [highDomain_isOpen.frontier_eq] at hK
  exact hK.2 ⟨hy',hv',hg₁,hg₂⟩

theorem high_first_face_parameter_exists {K : Coupling} (hK : K ∈ closure highDomain)
    (hface : faceRatio1 (K.1.re,K.2.re) = Real.cos K.1.im) :
    ∃ sgn a : ℝ, (sgn = -1 ∨ sgn = 1) ∧ |a| ≤ 1 ∧
      highFaceParameter sgn ((K.1.re,K.2.re),a) = K := by
  obtain ⟨hy,hv,_,_⟩ := closure_high_bounds hK
  have hg₂ := (closure_high_bounds hK).2.2.2
  have hac : Real.arccos (faceRatio1 (K.1.re,K.2.re)) = |K.1.im| := by
    rw [hface,←Real.cos_abs,Real.arccos_cos (abs_nonneg _) (by linarith [Real.pi_pos])]
  have hac₂ : |K.2.im| ≤ Real.arccos (faceRatio2 (K.1.re,K.2.re)) := by
    have he := Real.arccos_le_arccos hg₂
    rw [←Real.cos_abs K.2.im,Real.arccos_cos (abs_nonneg _) (by linarith [Real.pi_pos])] at he
    exact he
  obtain ⟨a,ha,hea⟩ : ∃ a : ℝ, |a| ≤ 1 ∧
      a*Real.arccos (faceRatio2 (K.1.re,K.2.re)) = K.2.im := by
    let R := Real.arccos (faceRatio2 (K.1.re,K.2.re))
    by_cases hR : R = 0
    · have hz : K.2.im = 0 := by change |K.2.im| ≤ R at hac₂; rw [hR] at hac₂; exact abs_nonpos_iff.mp hac₂
      exact ⟨0,by norm_num,by simp [hz]⟩
    · have hRpos : 0 < R := lt_of_le_of_ne (Real.arccos_nonneg _) (Ne.symm hR)
      refine ⟨K.2.im/R,?_,?_⟩
      · rw [abs_div,abs_of_pos hRpos,div_le_one hRpos]
        exact hac₂
      · exact div_mul_cancel₀ _ hR
  let sgn : ℝ := if K.1.im < 0 then -1 else 1
  have hs : sgn = -1 ∨ sgn = 1 := by dsimp [sgn]; split_ifs <;> simp
  have hes : sgn*Real.arccos (faceRatio1 (K.1.re,K.2.re)) = K.1.im := by
    rw [hac]
    dsimp [sgn]
    split_ifs with h
    · rw [abs_of_neg h]; ring
    · rw [abs_of_nonneg (le_of_not_gt h),one_mul]
  refine ⟨sgn,a,hs,ha,?_⟩
  apply Prod.ext <;> apply Complex.ext <;> simp [highFaceParameter,hes,hea]

end LinIsing.UISDC.RegularFace.Fiber
