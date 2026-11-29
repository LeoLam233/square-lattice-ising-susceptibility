import IsingCommon.UISDCFiberClosure

/-! Rectangular angular fibers, including zero radii and all translated
low-temperature periods. Selected original support is recorded declaration by
declaration in state/regular-fiber-reuse.tsv. -/
noncomputable section
namespace LinIsing.UISDC.RegularFace.Fiber
open Set Filter
open scoped Topology
attribute [local fun_prop] DomainTopology.real_tanh_continuous

def realProduct (v : ℝ × ℝ) : ℝ := Real.sinh |v.1| * Real.sinh |v.2|
def realSubcritical : Set (ℝ × ℝ) := {v | realProduct v < 1}
def regularRealSubcritical : Set (ℝ × ℝ) := {v | realProduct v < 1 ∧ v.1 ≠ 0 ∧ v.2 ≠ 0}

@[fun_prop] theorem realProduct_continuous : Continuous realProduct := by unfold realProduct; fun_prop

theorem realSubcritical_isOpen : IsOpen realSubcritical := isOpen_lt realProduct_continuous continuous_const

theorem realSubcritical_subset_closure_regular : realSubcritical ⊆ closure regularRealSubcritical := by
  intro v hv
  apply mem_closure_iff.mpr
  intro U hU hvU
  have hd := (dense_compl_singleton (0:ℝ)).prod (dense_compl_singleton (0:ℝ))
  obtain ⟨w,hw,hn⟩ := hd.inter_open_nonempty (U ∩ realSubcritical)
    (hU.inter realSubcritical_isOpen) ⟨v,hvU,hv⟩
  refine ⟨w,?_,?_⟩
  · exact hw.1
  · exact ⟨hw.2,hn.1,hn.2⟩

theorem realProduct_scale_lt {v : ℝ × ℝ} (hv : realProduct v ≤ 1)
    {t : ℝ} (ht : 0 < t) (ht1 : t < 1) : realProduct (t*v.1,t*v.2) < 1 := by
  by_cases h₁ : v.1 = 0
  · simp [realProduct,h₁]
  by_cases h₂ : v.2 = 0
  · simp [realProduct,h₂]
  have ha := abs_pos.mpr h₁
  have hb := abs_pos.mpr h₂
  have hta : t*|v.1| < |v.1| := by nlinarith
  have htb : t*|v.2| < |v.2| := by nlinarith
  have hsa := Real.sinh_lt_sinh.mpr hta
  have hsb := Real.sinh_lt_sinh.mpr htb
  have hnonneg : 0 < Real.sinh (t*|v.2|) := Real.sinh_pos_iff.mpr (mul_pos ht hb)
  have hpos : 0 < Real.sinh |v.1| := Real.sinh_pos_iff.mpr ha
  have hmul := mul_lt_mul hsa hsb.le hnonneg hpos.le
  dsimp [realProduct] at hv ⊢
  rw [abs_mul,abs_mul,abs_of_pos ht]
  exact hmul.trans_le hv

theorem realProduct_le_one_mem_closure_regular {v : ℝ × ℝ} (hv : realProduct v ≤ 1) :
    v ∈ closure regularRealSubcritical := by
  have hlim : Tendsto (fun t : ℝ => (t*v.1,t*v.2)) (𝓝[<] 1) (𝓝 v) := by
    simpa using (show Continuous (fun t : ℝ => (t*v.1,t*v.2)) by fun_prop).tendsto (1:ℝ) |>.mono_left nhdsWithin_le_nhds
  have hmem : ∀ᶠ t : ℝ in 𝓝[<] 1, (t*v.1,t*v.2) ∈ closure regularRealSubcritical := by
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0:ℝ)<1)] with t ht
    exact realSubcritical_subset_closure_regular (realProduct_scale_lt hv ht.1 ht.2)
  exact isClosed_closure.mem_of_tendsto hlim hmem

def faceRatio1 (v : ℝ × ℝ) : ℝ := Real.cosh v.1 * Real.tanh |v.2|
def faceRatio2 (v : ℝ × ℝ) : ℝ := Real.cosh v.2 * Real.tanh |v.1|

@[fun_prop] theorem faceRatio1_continuous : Continuous faceRatio1 := by unfold faceRatio1; fun_prop
@[fun_prop] theorem faceRatio2_continuous : Continuous faceRatio2 := by unfold faceRatio2; fun_prop

theorem faceRatio1_lt_one_iff (v : ℝ × ℝ) : faceRatio1 v < 1 ↔ realProduct v < 1 := by
  unfold faceRatio1 realProduct
  rw [← Real.cosh_abs v.1]
  exact raw_profile_high (abs_nonneg _) (abs_nonneg _)

theorem faceRatio2_lt_one_iff (v : ℝ × ℝ) : faceRatio2 v < 1 ↔ realProduct v < 1 := by
  unfold faceRatio2 realProduct
  rw [← Real.cosh_abs v.2,raw_profile_high (abs_nonneg _) (abs_nonneg _),mul_comm]

theorem faceRatio1_pos {v : ℝ × ℝ} (h : v.2 ≠ 0) : 0 < faceRatio1 v := by
  apply mul_pos (Real.cosh_pos _)
  simpa using Profiles.tanh_strictMono (abs_pos.mpr h)

theorem faceRatio2_pos {v : ℝ × ℝ} (h : v.1 ≠ 0) : 0 < faceRatio2 v := by
  apply mul_pos (Real.cosh_pos _)
  simpa using Profiles.tanh_strictMono (abs_pos.mpr h)

theorem cosine_scaled_arccos_gt {r a : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) (ha : |a| < 1) :
    r < Real.cos (a * Real.arccos r) := by
  have hpos := Real.arccos_pos.mpr hr1
  have hpi := Real.arccos_le_pi r
  have hlt : |a * Real.arccos r| < Real.arccos r := by
    rw [abs_mul,abs_of_pos hpos]
    nlinarith
  have hc := Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) hpi hlt
  rw [Real.cos_arccos (by linarith) hr1.le,Real.cos_abs] at hc
  exact hc

theorem scaled_arccos_strip {r a : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) (ha : |a| < 1) :
    |a * Real.arccos r| < Real.pi/2 := by
  have hpos := Real.arccos_pos.mpr hr1
  have hpi := Real.arccos_le_pi_div_two.mpr hr
  rw [abs_mul,abs_of_pos hpos]
  nlinarith

end LinIsing.UISDC.RegularFace.Fiber
