import IsingCommon.UISDCGibbsSpinFlip

/-! Exhaustion at the origin of every actual conditioned law bounds the
magnetization itself. Its second moment forces both extremal levels. -/
noncomputable section
namespace LinIsing.UISDC.Gibbs
open Set Filter MeasureTheory BoundaryJets.Physical
open scoped Topology BigOperators

theorem event_integral_bound {x y M : ℝ} (hx : 0≤x) (hy : 0≤y)
    (hM : Tendsto (External.plusMean x y) atTop (𝓝 M))
    {μ : Measure External.Configuration} [IsProbabilityMeasure μ] (hg : External.homogeneousGibbs x y μ)
    {m : External.Configuration→ℝ} (hmB : Measurable m)
    (hm : m=ᵐ[μ] magnetizationVector hg.2.1)
    (ht : ∀ (V : Finset LatticeSite) (σ ξ : External.Configuration),(∀ i∉V,σ i=ξ i) → m σ=m ξ)
    {S : Set ℝ} (hS : MeasurableSet S) (hp : μ (m ⁻¹' S)≠0) :
    |∫ σ in m ⁻¹' S,m σ ∂μ|≤μ.real (m ⁻¹' S)*M := by
  let E := m ⁻¹' S
  have hG := conditioned_gibbs hg hmB (representative_invariant hg.2.1 hm) ht hS hp
  have h := infinite_one_site_bound hx hy hM hG
  have hreal : 0<(μ E).toReal := ENNReal.toReal_pos hp (measure_ne_top μ E)
  rw [conditioned,integral_smul_measure,smul_eq_mul,physical_conditional_spin hg.2.1 hmB hm hS,
    ENNReal.toReal_inv,abs_mul,abs_of_pos (inv_pos.mpr hreal)] at h
  change |∫ σ in E,m σ ∂μ|≤(μ E).toReal*M
  calc _=(μ E).toReal*((μ E).toReal⁻¹*|∫ σ in E,m σ ∂μ|) := by rw [←mul_assoc,mul_inv_cancel₀ hreal.ne',one_mul]
       _≤_ := mul_le_mul_of_nonneg_left h hreal.le

theorem essential_upper_from_event {μ : Measure External.Configuration} [IsProbabilityMeasure μ]
    {m : External.Configuration→ℝ} (hm : Integrable m μ) {M : ℝ} (hM : 0≤M)
    (he : μ {σ | M<m σ} ≠ 0 →
      (∫ σ in {σ | M<m σ},m σ ∂μ)≤μ.real {σ | M<m σ}*M) : ∀ᵐ σ ∂μ,m σ≤M := by
  rw [ae_iff]
  change μ {σ | ¬m σ≤M}=0
  simp only [not_le]
  by_contra hp
  exact (not_lt_of_ge (he hp)) (setIntegral_gt_gt hM hm.integrableOn hp)

theorem saturated_magnetization {x y M : ℝ} (hx : 0≤x) (hy : 0≤y) (hM₀ : 0≤M)
    (hM : Tendsto (External.plusMean x y) atTop (𝓝 M))
    {μ : Measure External.Configuration} [IsProbabilityMeasure μ] (hg : External.homogeneousGibbs x y μ)
    (hsecond : (∫ σ,(magnetizationVector hg.2.1 σ)^2 ∂μ)=M^2) :
    ∃ m : External.Configuration→ℝ,Measurable m ∧ m=ᵐ[μ] magnetizationVector hg.2.1 ∧
      (∀ (V : Finset LatticeSite) (σ ξ : External.Configuration),(∀ i∉V,σ i=ξ i)→m σ=m ξ) ∧
      ∀ᵐ σ ∂μ,|m σ|=M := by
  obtain ⟨m,hmB,hm,ht⟩ := physical_tail_representative hg.2.1
  have hLp : MemLp m 2 μ := MemLp.ae_eq hm.symm (Lp.memLp _)
  have hInt := hLp.integrable (by norm_num)
  have bound := fun (S : Set ℝ) (hS : MeasurableSet S) (hp : μ (m ⁻¹' S)≠0) =>
    event_integral_bound hx hy hM hg hmB hm ht hS hp
  have hup : ∀ᵐ σ ∂μ,m σ≤M := essential_upper_from_event hInt hM₀
    (fun hp => (le_abs_self _).trans (bound (Ioi M) measurableSet_Ioi hp))
  have hlow : ∀ᵐ σ ∂μ,-m σ≤M := by
    apply essential_upper_from_event (m:=fun σ => -m σ) hInt.neg hM₀
    let E := m ⁻¹' Iio (-M)
    have he : {σ | M < -m σ}=E := by ext σ;change M < -m σ ↔ m σ < -M;constructor <;> intro h <;> linarith
    rw [he,integral_neg]
    intro hp
    exact (neg_le_abs _).trans (bound (Iio (-M)) measurableSet_Iio hp)
  have hpos : 0≤ᵐ[μ] (fun σ => M^2-(m σ)^2) := by
    filter_upwards [hup,hlow] with σ hu hl
    apply sub_nonneg.mpr
    nlinarith only [mul_nonneg (sub_nonneg.mpr hu) (show 0≤M+m σ by linarith)]
  have heq : (∫ σ,(m σ)^2 ∂μ)=M^2 := (integral_congr_ae (hm.fun_comp (fun a : ℝ => a^2))).trans hsecond
  have hz : (∫ σ,M^2-(m σ)^2 ∂μ)=0 := by
    rw [integral_sub (integrable_const _) hLp.integrable_sq,integral_const,probReal_univ,one_smul,heq,sub_self]
  have hae := (integral_eq_zero_iff_of_nonneg_ae hpos ((integrable_const _).sub hLp.integrable_sq)).mp hz
  refine ⟨m,hmB,hm,ht,?_⟩
  filter_upwards [hae] with σ hs
  change M^2-(m σ)^2=0 at hs
  nlinarith [sq_abs (m σ),abs_nonneg (m σ)]

end LinIsing.UISDC.Gibbs
