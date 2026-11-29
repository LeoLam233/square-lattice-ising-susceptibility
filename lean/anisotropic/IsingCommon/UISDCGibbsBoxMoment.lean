import IsingCommon.UISDCGibbsClustering

/-! The actual centered square spin average and its two-spin expectation. -/
noncomputable section
namespace LinIsing.UISDC.Gibbs
open Set Filter MeasureTheory BoundaryJets.Physical
open scoped Topology BigOperators

def boxAverage (L : ℕ) (σ : External.Configuration) : ℝ :=
  (((squareBox L).card:ℝ))⁻¹ * ∑ v∈squareBox L,External.spin σ v

theorem measurable_spin (v : LatticeSite) : Measurable (fun σ : External.Configuration => External.spin σ v) := by
  let f : Bool→ℝ := fun t => if t then 1 else -1
  exact (measurable_of_countable f).comp (measurable_pi_apply v)

theorem spin_norm (σ : External.Configuration) (v : LatticeSite) : ‖External.spin σ v‖=1 := by
  unfold External.spin
  split <;> norm_num

theorem spin_pair_integrable (μ : Measure External.Configuration) [IsProbabilityMeasure μ] (u v : LatticeSite) :
    Integrable (fun σ => External.spin σ u * External.spin σ v) μ := by
  apply (integrable_const (1:ℝ)).mono' ((measurable_spin u).mul (measurable_spin v)).aestronglyMeasurable
  refine Eventually.of_forall (fun σ => ?_)
  change ‖External.spin σ u*External.spin σ v‖≤1
  simp only [norm_mul,spin_norm,one_mul,le_refl]

theorem box_correlation (μ : Measure External.Configuration) [IsProbabilityMeasure μ] (L : ℕ) :
    (∫ σ,External.spin σ (0,0)*boxAverage L σ ∂μ) =
      (((squareBox L).card:ℝ))⁻¹ * ∑ v∈squareBox L,External.correlation μ v := by
  have hid (σ : External.Configuration) : External.spin σ (0,0)*boxAverage L σ=
      (((squareBox L).card:ℝ))⁻¹ * ∑ v∈squareBox L,External.spin σ (0,0)*External.spin σ v := by
    rw [boxAverage,←Finset.mul_sum]
    ring
  simp_rw [hid]
  rw [integral_const_mul,integral_finsetSum _ (fun v _ => spin_pair_integrable μ _ v)]
  rfl

theorem box_cardinality (L : ℕ) : (squareBox L).card=(2*L+1)^2 := by
  unfold squareBox
  simp only [Finset.product_eq_sprod,Finset.card_product,Int.card_Icc]
  have h : (↑L + 1 - -(L:ℤ)).toNat=2*L+1 := by omega
  rw [h,pow_two]

theorem box_card_tends : Tendsto (fun L : ℕ => ((squareBox L).card:ℝ)) atTop atTop := by
  apply tendsto_atTop_mono (f:=fun L : ℕ => (L:ℝ)) _ tendsto_natCast_atTop_atTop
  intro L
  rw [box_cardinality]
  exact_mod_cast (show L≤(2*L+1)^2 by nlinarith [Nat.zero_le L,sq_nonneg (2*L)])

theorem summed_clustering {r D : ℝ} (hr : 0<r) (h1 : r<1) (f : LatticeSite→ℝ)
    (h : ∀ v,|f v|≤D*r^(distanceIndex v)) : Summable (fun v => |f v|) := by
  have he := (InteriorSite.site_envelope_summable hr.le h1).mul_left D
  apply he.of_nonneg_of_le (fun _ => abs_nonneg _) (fun v => ?_)
  simpa only [InteriorSite.siteEnvelope,distanceIndex,pow_add] using h v

theorem box_moment_limit {μ : Measure External.Configuration} [IsProbabilityMeasure μ] (m : ℝ)
    (hs : Summable (fun v => |External.correlation μ v-m|)) :
    Tendsto (fun L => ∫ σ,External.spin σ (0,0)*boxAverage L σ ∂μ) atTop (𝓝 m) := by
  let f := fun v => External.correlation μ v-m
  let A := ∑' v,|f v|
  have hmaj (L : ℕ) : ‖(∫ σ,External.spin σ (0,0)*boxAverage L σ ∂μ)-m‖ ≤ A/((squareBox L).card:ℝ) := by
    let s := squareBox L
    have hpos : (0:ℝ)<(s.card:ℝ) := by dsimp [s];rw [box_cardinality];positivity
    have he : (s.card:ℝ)⁻¹*∑ v∈s,External.correlation μ v - m=(s.card:ℝ)⁻¹*∑ v∈s,f v := by
      simp only [f,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul]
      field_simp
    rw [box_correlation]
    change ‖(s.card:ℝ)⁻¹*∑ v∈s,External.correlation μ v - m‖ ≤ A/s.card
    rw [he,norm_mul,Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),div_eq_inv_mul]
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hpos.le)
    apply (norm_sum_le _ _).trans
    simpa [A,Real.norm_eq_abs] using hs.sum_le_tsum s (fun v _ => abs_nonneg (f v))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun _ => norm_nonneg _) hmaj (tendsto_const_nhds.div_atTop box_card_tends)

theorem published_box_limit (input : External.publishedONGP) (phase : Phase) {x y : ℝ} (h : realPhase phase x y) :
    ∃ μ : Measure External.Configuration,External.homogeneousGibbs x y μ ∧
      (∀ v,HasSum (fun k : ℕ => External.realPrefix phase (External.realP x y)*
        External.publishedSiteParticle x y v (particleIndex phase k)) (connectedValue phase x y μ v)) ∧
      (∃ c>0,∃ D≥0,∀ v,|connectedValue phase x y μ v|≤D*Real.exp (-c*(distanceIndex v:ℝ))) ∧
      Tendsto (fun L => ∫ σ,External.spin σ (0,0)*boxAverage L σ ∂μ) atTop
        (𝓝 (realSquaredMagnetization phase (External.realP x y))) := by
  obtain ⟨μ,hμ,hm,r,hr,h1,D,hD,hb⟩ := homogeneous_state_clustered input phase h
  let : IsProbabilityMeasure μ := hμ.1
  obtain ⟨c,hc,he⟩ := exponential_estimate hr h1 _ hb
  exact ⟨μ,hμ,hm,⟨c,hc,D,hD,he⟩,box_moment_limit _ (summed_clustering hr h1 _ hb)⟩

end LinIsing.UISDC.Gibbs
