import IsingCommon.StateClosure
import IsingCommon.RealAnisotropicClosed

/-! Direct physical theorem from the old four interfaces with the full original source signatures. Both routes are retained for audit. -/

namespace LinIsing.UISDC.RealSpin.Equality
noncomputable section
open RealPlane BoundaryJets.Physical Graph Two Gibbs Filter External MeasureTheory Edges
open scoped BigOperators Topology
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

open EqualRatio EnergyField Set

/-- Even the unused critical instance of the Gibbs propositions is included. -/
theorem all_sources :
    (∀ p x y, realPhase p x y → OrderedPlaneSeries p x y) ∧
    (∀ x y : ℝ, 0<x → 0<y → FiniteBoundaryComparison x y) ∧
    (∀ x y : ℝ, 0<x → 0<y → BoxStates x y) ∧
    (∀ x y : ℝ, 0<x → 0<y → HomogeneousPairMixture x y) ∧
    Graph.publishedFiniteGraphGHS :=
  ⟨scalar_expansion,finite_comparison,boxes_all,mixture_all,Four.finite_graph_ghs⟩

theorem via_equilibrium : publishedONGP :=
  RealPlane.real_spin_identification scalar_expansion finite_comparison boxes_all mixture_all

theorem all_high_states (x y : ℝ) (h : realPhase .high x y) :
    (∃! μ : Measure Configuration, IsProbabilityMeasure μ ∧ zeroFieldDLR x y μ) ∧
    ∀ μ : Measure Configuration, IsProbabilityMeasure μ → zeroFieldDLR x y μ →
      ∀ v : Λ,Tendsto (finiteTwoSpin x y v) atTop (𝓝 (correlation μ v)) ∧
        HasSum (fun k : ℕ => realPrefix .high (realP x y) *
          publishedSiteParticle x y v (particleIndex .high k)) (correlation μ v) :=
  ⟨high_dlr_unique via_equilibrium x y h,high_dlr_sites via_equilibrium x y h⟩

theorem all_axes_cluster {q : Phase} {x y : ℝ} (h : realPhase q x y)
    {μ : Measure Configuration} (hg : homogeneousGibbs x y μ) (R : ℕ)
    {v : Λ} (hv : v∉squareBox R) :
    |correlation μ v-magnet q x y^2|≤2*(External.plusMean x y R-magnet q x y) := by
  have hM:=plus_order h
  have e:=abs_le.mp (Plus.cluster_aux h.1.le h.2.1.le hM R hv)
  have hl : 0≤magnet q x y := Real.sqrt_nonneg _
  have hu : magnet q x y≤1 := by
    have u : magnet q x y^2 ≤ 1 :=
      le_of_tendsto (Plus.cluster_axis h.1.le h.2.1.le hM) (Eventually.of_forall
        (fun _=>Edges.pair_le_one h _))
    nlinarith
  have h₀ : 0≤External.plusMean x y R-magnet q x y := by linarith only [e.1,e.2]
  have hw:=mul_le_of_le_one_right h₀ hu
  have hz:=mul_nonneg h₀ hl
  rw [all_homogeneous_pairs h hg,abs_le]
  constructor <;> linarith only [hw,hz,h₀,e.1,e.2]

def Magnetic : Prop :=
  ∀ (phase : Phase) (β Jx Jy : ℝ), 0<β → 0<Jx → 0<Jy → realPhase phase (β*Jx) (β*Jy) →
    let m:=thermalMagnetization β Jx Jy
    let χ:=β*(∑' v,realConnected phase (β*Jx) (β*Jy) v)
    (∀ u,Tendsto (boxMean β Jx Jy (fun _=>u) 0) atTop (𝓝 (m u))) ∧
    susceptibility phase (((β*Jx:ℝ):ℂ),((β*Jy:ℝ):ℂ)) =
      ((∑' v,realConnected phase (β*Jx) (β*Jy) v:ℝ):ℂ) ∧
    match phase with
    | .high => HasDerivAt m χ 0
    | .low => HasDerivWithinAt m χ (Ici 0) 0

def Slices : Prop :=
  ∀ (phase : Phase) (t J r : ℝ), 0<t → 0<J → 0<r → realPhase phase (t/2) (r*t/2) →
    let β:=t/(2*J)
    let m:=thermalMagnetization β J (r*J)
    let χ:=β*∑' v,realConnected phase (t/2) (r*t/2) v
    (∀ u,Tendsto (boxMean β J (r*J) (fun _=>u) 0) atTop (𝓝 (m u))) ∧
      energySusceptibility phase r J (t:ℂ)=(χ:ℂ) ∧
      match phase with
      | .high => HasDerivAt m χ 0
      | .low => HasDerivWithinAt m χ (Ici 0) 0

/-- The eight conclusions with the actual thermodynamic identifications
and both applications of the physical field derivative. -/
theorem revised_anisotropic :
    publishedONGP ∧ Magnetic ∧ Slices ∧
    Targets.couplingDomainsTarget ∧ Targets.physicalFunctionsTarget ∧
    Orientation.jointBoundaryTarget ∧ Targets.fixedRatioTarget ∧ Targets.equalCouplingsTarget ∧
    FixedJets.boundaryDerivatives ∧ Orientation.sharpTarget ∧
    (Targets.differentialTranscendenceTarget ∧
      ∀ (p : Phase) (J s : ℝ), 0 < J → s ∈ ISO.realInterval (EqualRatio.shortPhase p) →
        ¬ISO.hasRationalGermRelation (SeparantProof.scalarEnergy p J) (s : ℂ)) := by
  have g:=all_sources.2.2.2.2
  refine ⟨via_equilibrium,?_,?_,RealPlane.manuscript_from_sources
    scalar_expansion finite_comparison boxes_all mixture_all⟩
  · intro p β Jx Jy hβ hx hy hph
    cases p <;> exact energy_field_derivative via_equilibrium g _ hβ hx hy hph
  · intro p t J r ht hJ hr hph
    cases p <;> exact temperature_slice_energy via_equilibrium g _ ht hJ hr hph

end
end LinIsing.UISDC.RealSpin.Equality

