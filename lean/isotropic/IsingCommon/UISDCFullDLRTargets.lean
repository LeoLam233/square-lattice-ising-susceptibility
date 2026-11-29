import IsingCommon.UISDCExternalSite

/-! The full, zero-field Gibbs specification and the statements at the end of §4.3. -/
noncomputable section
namespace LinIsing.UISDC.Gibbs
open Filter MeasureTheory BoundaryJets.Physical
open scoped Topology

/-- DLR conditional probabilities for the actual ferromagnetic nearest-neighbor weights,
tested on all exterior-measurable events of every finite site set. -/
def zeroFieldDLR (x y : ℝ) (μ : Measure External.Configuration) : Prop :=
  ∀ (V : Finset LatticeSite) (a : V → Bool) (E : Set External.Configuration),
    MeasurableSet E →
    (∀ σ ∈ E, ∀ ξ, (∀ i ∉ V, σ i = ξ i) → ξ ∈ E) →
    (∫ σ in E, (if (fun i : V => σ i) = a then (1 : ℝ) else 0) ∂μ) =
      ∫ σ in E, External.conditionalWeight x y V σ a ∂μ

/-- At vanishing plus-box magnetization, any two probability laws satisfying
the DLR equations on the full spin space coincide. -/
def zeroMagnetizationDLRTarget : Prop :=
  ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → Tendsto (External.plusMean x y) atTop (𝓝 0) →
    ∀ μ ν : Measure External.Configuration, IsProbabilityMeasure μ → IsProbabilityMeasure ν →
      zeroFieldDLR x y μ → zeroFieldDLR x y ν → μ = ν

/-- At every positive real HT coupling the published seed supplies existence
and the real plus magnetization for the unrestricted uniqueness statement. -/
def highDLRTarget : Prop :=
  External.publishedONGP → ∀ x y : ℝ, realPhase .high x y →
    ∃! μ : Measure External.Configuration, IsProbabilityMeasure μ ∧ zeroFieldDLR x y μ

/-- The squared magnetization is zero here. Every DLR state's two-spin
expectations are both the actual plus-box limits and the sums of the published HT particles. -/
def highDLRSiteTarget : Prop :=
  External.publishedONGP → ∀ x y : ℝ, realPhase .high x y →
    ∀ μ : Measure External.Configuration, IsProbabilityMeasure μ → zeroFieldDLR x y μ →
      ∀ v : LatticeSite,
        Tendsto (finiteTwoSpin x y v) atTop (𝓝 (External.correlation μ v)) ∧
        HasSum (fun k : ℕ => External.realPrefix .high (External.realP x y) *
          External.publishedSiteParticle x y v (particleIndex .high k)) (External.correlation μ v)

end LinIsing.UISDC.Gibbs
