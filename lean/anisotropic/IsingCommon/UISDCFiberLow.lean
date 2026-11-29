import IsingCommon.UISDCFiberCosine

/-! Rectangular angular fibers, including zero radii and all translated
low-temperature periods. Selected original support is recorded declaration by
declaration in state/regular-fiber-reuse.tsv. -/
noncomputable section
namespace LinIsing.UISDC.RegularFace.Fiber
open Set Filter
open scoped Topology
attribute [local fun_prop] DomainTopology.real_tanh_continuous

def positiveRealSubcritical : Set (ℝ × ℝ) :=
  {v | realProduct v < 1 ∧ 0 < v.1 ∧ 0 < v.2}

theorem nonnegative_realProduct_mem_closure_positive {v : ℝ × ℝ}
    (hx : 0 ≤ v.1) (hu : 0 ≤ v.2) (hp : realProduct v ≤ 1) :
    v ∈ closure positiveRealSubcritical := by
  have hm : MapsTo (fun w : ℝ × ℝ => (|w.1|,|w.2|))
      regularRealSubcritical positiveRealSubcritical := by
    intro w hw
    exact ⟨by simpa [realProduct] using hw.1,abs_pos.mpr hw.2.1,abs_pos.mpr hw.2.2⟩
  have hc : Continuous (fun w : ℝ × ℝ => (|w.1|,|w.2|)) := by fun_prop
  have hh := hm.closure hc (realProduct_le_one_mem_closure_regular hp)
  simpa only [abs_of_nonneg hx,abs_of_nonneg hu,Prod.mk.eta] using hh

/-- All periods and both reflected cosine charts are retained. -/
def lowFaceParameter (k l : ℤ) (sgn τ : ℝ) (q : (ℝ × ℝ) × ℝ) : Coupling :=
  ((q.1.1 : ℂ) + ((k:ℝ)*Real.pi+sgn*Real.arccos (faceRatio1 q.1) : ℝ)*Complex.I,
   (q.1.2 : ℂ) + (2*(l:ℝ)*Real.pi+
     τ*(Real.pi/2+q.2*(Real.pi/2-Real.arccos (faceRatio2 q.1))) : ℝ)*Complex.I)

@[fun_prop] theorem lowFaceParameter_continuous (k l : ℤ) (sgn τ : ℝ) :
    Continuous (lowFaceParameter k l sgn τ) := by unfold lowFaceParameter; fun_prop

theorem lowFaceParameter_coordinates (k l : ℤ) (sgn τ : ℝ) (q : (ℝ × ℝ) × ℝ) :
    (lowFaceParameter k l sgn τ q).1.re = q.1.1 ∧
    (lowFaceParameter k l sgn τ q).2.re = q.1.2 ∧
    (lowFaceParameter k l sgn τ q).1.im = (k:ℝ)*Real.pi+sgn*Real.arccos (faceRatio1 q.1) ∧
    (lowFaceParameter k l sgn τ q).2.im = 2*(l:ℝ)*Real.pi+
      τ*(Real.pi/2+q.2*(Real.pi/2-Real.arccos (faceRatio2 q.1))) := by
  simp [lowFaceParameter]

theorem lowFaceParameter_frontier (k l : ℤ) {sgn τ : ℝ}
    (hs : sgn = -1 ∨ sgn = 1) (hτ : τ = -1 ∨ τ = 1)
    {v : ℝ × ℝ} (hv : v ∈ positiveRealSubcritical) {a : ℝ} (ha : |a| < 1) :
    lowFaceParameter k l sgn τ (v,a) ∈ frontier lowDomain := by
  have hr₁ := faceRatio1_pos hv.2.2.ne'
  have hr₂ := faceRatio2_pos hv.2.1.ne'
  have h₁ := (faceRatio1_lt_one_iff v).mpr hv.1
  have h₂ := (faceRatio2_lt_one_iff v).mpr hv.1
  have hcos := abs_cos_chart k hs hr₁.le h₁.le
  have hfree := cosine_free_chart_strict l hτ hr₂ h₂ ha
  rw [lowDomain_isOpen.frontier_eq]
  refine ⟨?_,?_⟩
  · apply closure_low_of_nonstrict
    · simpa [lowFaceParameter] using hv.2.1.le
    · simpa [lowFaceParameter] using hv.2.2.le
    · simpa [lowFaceParameter,faceRatio1,abs_of_pos hv.2.2] using hcos.le
    · simpa [lowFaceParameter,faceRatio2,abs_of_pos hv.2.1] using hfree.le
  · intro hm
    have hh := hm.2.2.1
    simp only [lowFaceParameter,Complex.add_re,Complex.ofReal_re,Complex.mul_re,
      Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,sub_zero,add_zero,
      Complex.add_im,Complex.mul_im,zero_add,mul_one] at hh
    rw [hcos] at hh
    have he : faceRatio1 v = Real.cosh v.1*Real.tanh v.2 := by simp [faceRatio1,abs_of_pos hv.2.2]
    rw [he] at hh
    exact (lt_irrefl _) hh

theorem realProduct_le_one_of_frontier_low {K : Coupling} (hK : K ∈ frontier lowDomain) :
    realProduct (K.1.re,K.2.re) ≤ 1 := by
  obtain ⟨hx,hu,_,_⟩ := closure_low_bounds (frontier_subset_closure hK)
  by_contra hn
  have hp : 1 < Real.sinh K.1.re*Real.sinh K.2.re := by
    simpa [realProduct,abs_of_nonneg hx,abs_of_nonneg hu] using lt_of_not_ge hn
  have hx' : 0 < K.1.re := by
    by_contra h
    have he : K.1.re = 0 := le_antisymm (le_of_not_gt h) hx
    norm_num [he] at hp
  have hu' : 0 < K.2.re := by
    by_contra h
    have he : K.2.re = 0 := le_antisymm (le_of_not_gt h) hu
    norm_num [he] at hp
  have h₁ := (raw_profile_low hx hu).mpr hp
  have h₂ := (raw_profile_low hu hx).mpr (by simpa [mul_comm] using hp)
  have hm : K ∈ lowDomain := ⟨hx',hu', (Real.abs_cos_le_one _).trans_lt h₁,
    (Real.abs_cos_le_one _).trans_lt h₂⟩
  exact (lowDomain_isOpen.frontier_eq ▸ hK).2 hm

theorem low_boundary_active_face {K : Coupling} (hK : K ∈ frontier lowDomain) :
    faceRatio1 (K.1.re,K.2.re) = |Real.cos K.1.im| ∨
    faceRatio2 (K.1.re,K.2.re) = |Real.cos K.2.im| := by
  obtain ⟨hx,hu,_,_⟩ := closure_low_bounds (frontier_subset_closure hK)
  obtain ⟨h₁,h₂⟩ := (closure_low_bounds (frontier_subset_closure hK)).2.2
  by_contra hn
  push Not at hn
  have he₁ : faceRatio1 (K.1.re,K.2.re) = Real.cosh K.1.re*Real.tanh K.2.re := by
    simp [faceRatio1,abs_of_nonneg hu]
  have he₂ : faceRatio2 (K.1.re,K.2.re) = Real.cosh K.2.re*Real.tanh K.1.re := by
    simp [faceRatio2,abs_of_nonneg hx]
  have hg₁ : |Real.cos K.1.im| < Real.cosh K.1.re*Real.tanh K.2.re := by
    exact lt_of_le_of_ne h₁ (by simpa only [he₁,ne_eq,eq_comm] using hn.1)
  have hg₂ : |Real.cos K.2.im| < Real.cosh K.2.re*Real.tanh K.1.re := by
    exact lt_of_le_of_ne h₂ (by simpa only [he₂,ne_eq,eq_comm] using hn.2)
  have hx' : 0 < K.1.re := by
    by_contra h
    have he : K.1.re = 0 := le_antisymm (le_of_not_gt h) hx
    have hh : |Real.cos K.2.im| < 0 := by simpa [he] using hg₂
    exact (not_lt_of_ge (abs_nonneg _)) hh
  have hu' : 0 < K.2.re := by
    by_contra h
    have he : K.2.re = 0 := le_antisymm (le_of_not_gt h) hu
    have hh : |Real.cos K.1.im| < 0 := by simpa [he] using hg₁
    exact (not_lt_of_ge (abs_nonneg _)) hh
  exact (lowDomain_isOpen.frontier_eq ▸ hK).2 ⟨hx',hu',hg₁,hg₂⟩

private theorem faceRatios_closed_bounds {v : ℝ × ℝ} (hp : realProduct v ≤ 1) :
    0 ≤ faceRatio1 v ∧ faceRatio1 v ≤ 1 ∧ 0 ≤ faceRatio2 v ∧ faceRatio2 v ≤ 1 := by
  have hn (x u : ℝ) : 0 ≤ Real.cosh x*Real.tanh |u| := by
    have ht : 0 ≤ Real.tanh |u| := by simpa using Profiles.tanh_strictMono.monotone (abs_nonneg u)
    exact mul_nonneg (Real.cosh_pos _).le ht
  have h₁ : faceRatio1 v ≤ 1 := by
    by_contra h
    have hh := (raw_profile_low (abs_nonneg v.1) (abs_nonneg v.2)).mp
      (show 1 < Real.cosh |v.1| * Real.tanh |v.2| by simpa [Real.cosh_abs,faceRatio1] using lt_of_not_ge h)
    exact (not_lt_of_ge hp) hh
  have h₂ : faceRatio2 v ≤ 1 := by
    by_contra h
    have hh := (raw_profile_low (abs_nonneg v.2) (abs_nonneg v.1)).mp
      (show 1 < Real.cosh |v.2| * Real.tanh |v.1| by simpa [Real.cosh_abs,faceRatio2] using lt_of_not_ge h)
    exact (not_lt_of_ge hp) (by simpa [realProduct,mul_comm] using hh)
  exact ⟨hn _ _,h₁,hn _ _,h₂⟩

theorem low_first_face_parameter_exists {K : Coupling} (hK : K ∈ frontier lowDomain)
    (hface : faceRatio1 (K.1.re,K.2.re) = |Real.cos K.1.im|) :
    ∃ k l : ℤ, ∃ sgn τ a : ℝ, (sgn = -1 ∨ sgn = 1) ∧ (τ = -1 ∨ τ = 1) ∧
      |a| ≤ 1 ∧ lowFaceParameter k l sgn τ ((K.1.re,K.2.re),a) = K := by
  obtain ⟨hx,hu,_,_⟩ := closure_low_bounds (frontier_subset_closure hK)
  have hfree := (closure_low_bounds (frontier_subset_closure hK)).2.2.2
  obtain ⟨_,_,hr₂,hr₂1⟩ := faceRatios_closed_bounds (realProduct_le_one_of_frontier_low hK)
  obtain ⟨k,sgn,hs,he₁⟩ := abs_cos_chart_representation hface.symm
  obtain ⟨l,τ,a,hτ,ha,he₂⟩ := cosine_free_chart_representation hr₂ hr₂1
    (show |Real.cos K.2.im| ≤ faceRatio2 (K.1.re,K.2.re) by
      simpa [faceRatio2,abs_of_nonneg hx] using hfree)
  refine ⟨k,l,sgn,τ,a,hs,hτ,ha,?_⟩
  apply Prod.ext <;> apply Complex.ext <;> simp [lowFaceParameter,←he₁,←he₂]

end LinIsing.UISDC.RegularFace.Fiber
