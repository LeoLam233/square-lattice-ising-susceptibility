import IsingCommon.ManuscriptPeriodicModel
import IsingCommon.UISDCGibbsTail
import IsingCommon.UISDCGibbsClustering
import IsingCommon.UISDCCompletePhysicalMain

/-! The passage from the two-spin formula on periodic rectangles to a single
infinite-volume state, all displacements, and the plus-box one-spin mean. -/
noncomputable section
namespace LinIsing.UISDC.FixedJets

/-- Theorem 2.1(vi) on both sides of a regular face, at every first tail index n ≥ 2. -/
def boundaryDerivatives : Prop :=
  Collar.allCutoffBudget Collar.Admissible Collar.strip Collar.inside Collar.upperLocalHolomorphic ∧
  Collar.allCutoffBudget Orientation.lowerCollarAdmissible Orientation.lowerStrip
    Orientation.lowerInside Orientation.lowerLocalHolomorphic ∧
  Collar.isotropicBudgetTarget ∧ Quantitative.finitePhysicalJetsTarget

theorem manuscript_boundary_derivatives : boundaryDerivatives :=
  ⟨Noncollinear.noncollinear_budget_all_cutoffs, Orientation.lower_budget_all_cutoffs,
    EqualRatio.manuscript_isotropic_budget, manuscript_finite_physical_jets⟩

end LinIsing.UISDC.FixedJets

namespace LinIsing.UISDC.RealPlane
open Filter Set MeasureTheory External BoundaryJets.Physical
open scoped Topology BigOperators

def freeWeight (x y : ℝ) (R : ℕ) (σ : IsingConfiguration (squareBox R)) : ℝ :=
  let bond := fun (v u : LatticeSite) => if u ∈ squareBox R then plusSpin σ v * plusSpin σ u else 0
  Real.exp (x * ∑ v ∈ squareBox R, bond v (v.1+1,v.2)) *
    Real.exp (y * ∑ v ∈ squareBox R, bond v (v.1,v.2+1))

def freeTwoSpin (x y : ℝ) (v : LatticeSite) (R : ℕ) : ℝ :=
  (∑ σ, freeWeight x y R σ * plusSpin σ 0 * plusSpin σ v) / ∑ σ, freeWeight x y R σ

def PlusPairLimit (x y : ℝ) (μ : Measure Configuration) : Prop :=
  ∀ v, Tendsto (finiteTwoSpin x y v) atTop (𝓝 (correlation μ v))

/-- The finite-volume GKS comparison for a square embedded in a rectangular torus. -/
def FiniteBoundaryComparison (x y : ℝ) : Prop :=
  ∀ (v : LatticeSite) (R : ℕ), v ∈ squareBox R →
    ∀ᶠ w : ℕ in atTop, ∀ᶠ l : ℕ in atTop,
      freeTwoSpin x y v R ≤ periodicPair x y v w l ∧
      periodicPair x y v w l ≤ finiteTwoSpin x y v R

/-- Ordinary zero-field Gibbs limits, without prescribing a value for any spin moment. -/
def BoxStates (x y : ℝ) : Prop :=
  ∃ μ ν : Measure Configuration, homogeneousGibbs x y μ ∧ homogeneousGibbs x y ν ∧
    PlusPairLimit x y μ ∧ (∀ v, Tendsto (freeTwoSpin x y v) atTop (𝓝 (correlation ν v))) ∧
    ∃ m : ℝ, 0 ≤ m ∧ Tendsto (External.plusMean x y) atTop (𝓝 m) ∧
      Tendsto (fun n : ℕ => correlation μ ((n : ℤ),0)) atTop (𝓝 (m^2))

def flippedPair (μ : Measure Configuration) (v : LatticeSite) : ℝ :=
  ∫ σ, (-spin σ (0,0)) * (-spin σ v) ∂μ

/-- Raoufi's mixture identity, restricted to local two-spin observables.
The plus component is anchored to the actual plus-box exhaustion. -/
def HomogeneousPairMixture (x y : ℝ) : Prop :=
  ∀ μ ν : Measure Configuration, homogeneousGibbs x y μ → PlusPairLimit x y μ →
    homogeneousGibbs x y ν → ∃ t ∈ Icc (0 : ℝ) 1,
      ∀ v, correlation ν v = t * correlation μ v + (1-t) * flippedPair μ v

theorem equal_even_moments {x y : ℝ} (mix : HomogeneousPairMixture x y)
    {μ ν : Measure Configuration} (hμ : homogeneousGibbs x y μ) (hp : PlusPairLimit x y μ)
    (hν : homogeneousGibbs x y ν) (v : LatticeSite) : correlation ν v = correlation μ v := by
  obtain ⟨t, _, ht⟩ := mix μ ν hμ hp hν
  have even : flippedPair μ v = correlation μ v := by simp [flippedPair, correlation]
  rw [ht v, even]
  ring

theorem periodic_is_plus {phase : Phase} {x y : ℝ}
    (ff : PlaneFormFactorsAt phase x y) (comp : FiniteBoundaryComparison x y)
    {μ ν : Measure Configuration} (hp : PlusPairLimit x y μ)
    (hf : ∀ v, Tendsto (freeTwoSpin x y v) atTop (𝓝 (correlation ν v)))
    (even : ∀ v, correlation ν v = correlation μ v) (v : LatticeSite) :
    planePair x y v = correlation μ v := by
  have bounds : ∀ᶠ R : ℕ in atTop,
      freeTwoSpin x y v R ≤ planePair x y v ∧ planePair x y v ≤ finiteTwoSpin x y v R := by
    filter_upwards [Gibbs.finite_in_box {v}] with R hR
    have hw := comp v R (hR (Finset.mem_singleton_self v))
    have hc : ∀ᶠ w : ℕ in atTop,
        freeTwoSpin x y v R ≤ cylinderPair x y v w ∧ cylinderPair x y v w ≤ finiteTwoSpin x y v R := by
      filter_upwards [hw] with w hl
      exact ⟨ge_of_tendsto ((ff v).1 w) (hl.mono fun _ h => h.1),
        le_of_tendsto ((ff v).1 w) (hl.mono fun _ h => h.2)⟩
    exact ⟨ge_of_tendsto (ff v).2.1 (hc.mono fun _ h => h.1),
      le_of_tendsto (ff v).2.1 (hc.mono fun _ h => h.2)⟩
  apply le_antisymm (ge_of_tendsto (hp v) (bounds.mono fun _ h => h.2))
  rw [← even v]
  exact le_of_tendsto (hf v) (bounds.mono fun _ h => h.1)

/-- The plane vacuum is the large-distance limit along the transfer axis.
The majorant used here was proved from the independent-circle site integral. -/
theorem plane_axis_limit {phase : Phase} {x y : ℝ} (h : realPhase phase x y)
    (ff : PlaneFormFactorsAt phase x y) :
    Tendsto (fun n : ℕ => planePair x y ((n : ℤ),0)) atTop
      (𝓝 (realSquaredMagnetization phase (realP x y))) := by
  obtain ⟨r,hr,h1,M,hM,hM₀,hb⟩ := Gibbs.real_site_majorant phase h
  let d := realSquaredMagnetization phase (realP x y)
  have estimate (v : LatticeSite) : ‖planePair x y v - d‖ ≤ (∑' k,M k)*r^(Gibbs.distanceIndex v) := by
    let f := fun k : ℕ => realPrefix phase (realP x y)*publishedSiteParticle x y v (particleIndex phase k)
    have hm := hM.mul_right (r^(Gibbs.distanceIndex v))
    have hn : Summable (fun k => ‖f k‖) := hm.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun k => by simpa [f,Real.norm_eq_abs] using hb k v)
    have hv : ∑' k,f k=planePair x y v-d := (ff v).2.2.tsum_eq
    rw [← hv]
    apply (norm_tsum_le_tsum_norm hn).trans
    rw [←tsum_mul_right]
    exact hn.tsum_le_tsum (fun k => by simpa [f,Real.norm_eq_abs] using hb k v) hm
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero (fun _ => norm_nonneg _)
    (fun n => by simpa [Gibbs.distanceIndex,d] using estimate ((n:ℤ),0))
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr.le h1).const_mul (∑' k,M k)

theorem state_and_order_parameter {phase : Phase} {x y : ℝ} (h : realPhase phase x y)
    (ff : PlaneFormFactorsAt phase x y) (hc : FiniteBoundaryComparison x y)
    (boxes : BoxStates x y) (mix : HomogeneousPairMixture x y) :
    Tendsto (External.plusMean x y) atTop (𝓝 (Real.sqrt (realSquaredMagnetization phase (realP x y)))) ∧
    ∃ μ : Measure Configuration, homogeneousGibbs x y μ ∧ ∀ v,
      HasSum (fun k : ℕ => realPrefix phase (realP x y)*publishedSiteParticle x y v (particleIndex phase k))
        (correlation μ v - realSquaredMagnetization phase (realP x y)) := by
  obtain ⟨μ,ν,hμ,hν,hp,hf,m,hm,hmL,cluster⟩ := boxes
  have he := periodic_is_plus ff hc hp hf (equal_even_moments mix hμ hp hν)
  have ha := plane_axis_limit h ff
  simp only [he] at ha
  have hm2 := tendsto_nhds_unique cluster ha
  refine ⟨?_,μ,hμ,fun v => ?_⟩
  · rwa [← hm2, Real.sqrt_sq hm]
  · simpa only [he] using (ff v).2.2

/-- The full historical real-spin contract is now derived from inputs about
periodic scalar moments, finite boundary comparisons and equilibrium states. -/
theorem real_spin_identification
    (ff : ∀ p x y, realPhase p x y → OrderedPlaneSeries p x y)
    (hc : ∀ x y : ℝ, 0<x → 0<y → FiniteBoundaryComparison x y)
    (boxes : ∀ x y : ℝ, 0<x → 0<y → BoxStates x y)
    (mix : ∀ x y : ℝ, 0<x → 0<y → HomogeneousPairMixture x y) : publishedONGP :=
  by
    intro p x y h
    apply state_and_order_parameter h _ (hc x y h.1 h.2.1) (boxes x y h.1 h.2.1) (mix x y h.1 h.2.1)
    apply unordered_plane_series (ff p x y h)
    obtain ⟨r,_,_,M,hM,_,hb⟩ := Gibbs.real_site_majorant p h
    intro v
    apply Summable.of_norm
    exact (hM.mul_right (r^Gibbs.distanceIndex v)).of_nonneg_of_le (fun _=>norm_nonneg _)
      (fun k=>by simpa only [Real.norm_eq_abs] using hb k v)

theorem manuscript_from_sources
    (ff : ∀ p x y, realPhase p x y → OrderedPlaneSeries p x y)
    (hc : ∀ x y : ℝ, 0<x → 0<y → FiniteBoundaryComparison x y)
    (boxes : ∀ x y : ℝ, 0<x → 0<y → BoxStates x y)
    (mix : ∀ x y : ℝ, 0<x → 0<y → HomogeneousPairMixture x y) :
    Targets.couplingDomainsTarget ∧ Targets.physicalFunctionsTarget ∧
    Orientation.jointBoundaryTarget ∧ Targets.fixedRatioTarget ∧ Targets.equalCouplingsTarget ∧
    FixedJets.boundaryDerivatives ∧ Orientation.sharpTarget ∧
    (Targets.differentialTranscendenceTarget ∧
      ∀ (p : Phase) (J s : ℝ), 0 < J → s ∈ ISO.realInterval (EqualRatio.shortPhase p) →
        ¬ISO.hasRationalGermRelation (SeparantProof.scalarEnergy p J) (s : ℂ)) := by
  obtain ⟨domains, functions, boundary, ratios, equal, _, sharp, transcendence⟩ :=
    complete_physical_main (real_spin_identification ff hc boxes mix)
  exact ⟨domains, functions, boundary, ratios, equal, FixedJets.manuscript_boundary_derivatives,
    sharp, transcendence, fun p J s hJ hs =>
      ((PhysicalDifferential.manuscript_differential_over_rational_fields.2.2 p J s hJ hs).1)⟩

end LinIsing.UISDC.RealPlane
