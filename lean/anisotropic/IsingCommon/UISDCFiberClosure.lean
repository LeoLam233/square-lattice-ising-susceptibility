import IsingCommon.UISDCFaceFibers

/-! Rectangular angular fibers, including zero radii and all translated
low-temperature periods. Selected original support is recorded declaration by
declaration in state/regular-fiber-reuse.tsv. -/
noncomputable section
namespace LinIsing.UISDC.RegularFace.Fiber
open Set Filter
open scoped Topology
attribute [local fun_prop] DomainTopology.real_tanh_continuous

private theorem high_scaled_strict {x u y t : ℝ} (ht : 0 ≤ t) (ht1 : t < 1)
    (hy : |y| ≤ Real.pi / 2) (hg : Real.cosh x * Real.tanh |u| ≤ Real.cos y) :
    Real.cosh (t*x) * Real.tanh |t*u| < Real.cos (t*y) := by
  have hy' : |t*y| < Real.pi / 2 := by
    rw [abs_mul, abs_of_nonneg ht]
    calc t * |y| ≤ t * (Real.pi / 2) := mul_le_mul_of_nonneg_left hy ht
         _ < Real.pi / 2 := by nlinarith [Real.pi_pos]
  by_cases hu : u = 0
  · simp only [hu,mul_zero,abs_zero,Real.tanh_zero,mul_zero]
    exact Real.cos_pos_of_mem_Ioo (abs_lt.mp hy')
  have hc : Real.cosh (t*x) ≤ Real.cosh x := by
    apply Real.cosh_le_cosh.mpr
    rw [abs_mul,abs_of_nonneg ht]
    exact mul_le_of_le_one_left (abs_nonneg x) ht1.le
  have htanh : Real.tanh |t*u| < Real.tanh |u| := by
    apply Profiles.tanh_strictMono
    rw [abs_mul,abs_of_nonneg ht]
    exact mul_lt_of_lt_one_left (abs_pos.mpr hu) ht1
  have hn : 0 ≤ Real.tanh |t*u| := by
    simpa using Profiles.tanh_strictMono.monotone (abs_nonneg (t*u))
  calc Real.cosh (t*x) * Real.tanh |t*u|
      ≤ Real.cosh x * Real.tanh |t*u| := mul_le_mul_of_nonneg_right hc hn
    _ < Real.cosh x * Real.tanh |u| := mul_lt_mul_of_pos_left htanh (Real.cosh_pos x)
    _ ≤ Real.cos y := hg
    _ ≤ Real.cos (t*y) := DomainTopology.cos_scale_ge ht ht1.le
      (by linarith [Real.pi_pos])

theorem scale_mem_high_of_nonstrict {K : Coupling}
    (hy : |K.1.im| ≤ Real.pi/2) (hv : |K.2.im| ≤ Real.pi/2)
    (hg₁ : Real.cosh K.1.re * Real.tanh |K.2.re| ≤ Real.cos K.1.im)
    (hg₂ : Real.cosh K.2.re * Real.tanh |K.1.re| ≤ Real.cos K.2.im)
    {t : ℝ} (ht : 0 ≤ t) (ht1 : t < 1) : t • K ∈ highDomain := by
  have hscale : ∀ y : ℝ, |y| ≤ Real.pi/2 → |t*y| < Real.pi/2 := by
    intro y hy
    rw [abs_mul,abs_of_nonneg ht]
    calc t*|y| ≤ t*(Real.pi/2) := mul_le_mul_of_nonneg_left hy ht
         _ < Real.pi/2 := by nlinarith [Real.pi_pos]
  simpa only [highDomain,Set.mem_ofPred_eq,Prod.smul_fst,Prod.smul_snd,
    Complex.smul_re,Complex.smul_im,smul_eq_mul] using
    And.intro (hscale _ hy) (And.intro (hscale _ hv)
      (And.intro (high_scaled_strict ht ht1 hy hg₁) (high_scaled_strict ht ht1 hv hg₂)))

private theorem low_raise_strict {x u δ : ℝ} (hx : 0 ≤ x) (hu : 0 ≤ u) (hδ : 0 < δ) :
    Real.cosh x * Real.tanh u < Real.cosh (x+δ) * Real.tanh (u+δ) := by
  have hc : Real.cosh x ≤ Real.cosh (x+δ) := by
    rw [Real.cosh_le_cosh,abs_of_nonneg hx,abs_of_pos (by linarith)]
    linarith
  have hn : 0 ≤ Real.tanh u := by
    simpa using Profiles.tanh_strictMono.monotone hu
  calc Real.cosh x * Real.tanh u ≤ Real.cosh (x+δ) * Real.tanh u :=
      mul_le_mul_of_nonneg_right hc hn
    _ < Real.cosh (x+δ) * Real.tanh (u+δ) :=
      mul_lt_mul_of_pos_left (Profiles.tanh_strictMono (by linarith))
        (Real.cosh_pos _)

/-- A common positive real translation opens every low-temperature boundary point. -/
theorem raise_mem_low_of_nonstrict {K : Coupling}
    (hx : 0 ≤ K.1.re) (hu : 0 ≤ K.2.re)
    (hg₁ : |Real.cos K.1.im| ≤ Real.cosh K.1.re * Real.tanh K.2.re)
    (hg₂ : |Real.cos K.2.im| ≤ Real.cosh K.2.re * Real.tanh K.1.re)
    {δ : ℝ} (hδ : 0 < δ) : K + ((δ : ℂ),(δ : ℂ)) ∈ lowDomain := by
  refine ⟨by simpa using (show 0 < K.1.re+δ by linarith),
    by simpa using (show 0 < K.2.re+δ by linarith),?_,?_⟩
  · simpa using hg₁.trans_lt (low_raise_strict hx hu hδ)
  · simpa using hg₂.trans_lt (low_raise_strict hu hx hδ)

theorem closure_high_of_nonstrict {K : Coupling}
    (hy : |K.1.im| ≤ Real.pi/2) (hv : |K.2.im| ≤ Real.pi/2)
    (hg₁ : Real.cosh K.1.re * Real.tanh |K.2.re| ≤ Real.cos K.1.im)
    (hg₂ : Real.cosh K.2.re * Real.tanh |K.1.re| ≤ Real.cos K.2.im) :
    K ∈ closure highDomain := by
  apply mem_closure_iff_nhds.mpr
  intro U hU
  have hc : Continuous (fun t : ℝ => t • K) := by fun_prop
  have hN : (fun t : ℝ => t • K) ⁻¹' U ∈ 𝓝 (1 : ℝ) := by
    apply hc.continuousAt.preimage_mem_nhds
    simpa using hU
  have hcl : (1 : ℝ) ∈ closure (Ioo 0 1) := by
    rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]; simp
  obtain ⟨t,htN,ht⟩ := mem_closure_iff_nhds.mp hcl _ hN
  exact ⟨t • K,htN,scale_mem_high_of_nonstrict hy hv hg₁ hg₂ ht.1.le ht.2⟩


theorem closure_low_of_nonstrict {K : Coupling}
    (hx : 0 ≤ K.1.re) (hu : 0 ≤ K.2.re)
    (hg₁ : |Real.cos K.1.im| ≤ Real.cosh K.1.re * Real.tanh K.2.re)
    (hg₂ : |Real.cos K.2.im| ≤ Real.cosh K.2.re * Real.tanh K.1.re) :
    K ∈ closure lowDomain := by
  apply mem_closure_iff_nhds.mpr
  intro U hU
  have hc : Continuous (fun δ : ℝ => K + ((δ : ℂ),(δ : ℂ))) := by fun_prop
  have hN : (fun δ : ℝ => K + ((δ : ℂ),(δ : ℂ))) ⁻¹' U ∈ 𝓝 (0 : ℝ) := by
    apply hc.continuousAt.preimage_mem_nhds
    change U ∈ 𝓝 (K + (0 : Coupling))
    simpa using hU
  have hcl : (0 : ℝ) ∈ closure (Ioi 0) := by rw [closure_Ioi]; simp
  obtain ⟨δ,hδN,hδ⟩ := mem_closure_iff_nhds.mp hcl _ hN
  exact ⟨K + ((δ : ℂ),(δ : ℂ)),hδN,raise_mem_low_of_nonstrict hx hu hg₁ hg₂ hδ⟩

end LinIsing.UISDC.RegularFace.Fiber
