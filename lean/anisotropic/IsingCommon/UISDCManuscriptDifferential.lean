import IsingCommon.UISDCPhysicalDifferentialAssembly
import IsingCommon.UISDCPhysicalFixedRatios

/-! Theorem 2.1(viii), original 286–293 and 2797–2814. The actual
fixed-ratio natural boundaries and physical finite-jet collars now feed
the separant criterion independently in each required physical variable. -/
namespace LinIsing.UISDC.PhysicalDifferential
noncomputable section
open Set Targets SeparantProof

theorem manuscript_differential_transcendence : differentialTranscendenceTarget :=
  all_cleared_germs_of_fixed_boundaries PhysicalBoundary.manuscript_fixed_ratios

theorem manuscript_differential_over_rational_fields :
    (∀ phase : Phase,∀ s∈(if phase=.high then disk else exterior),
      ¬ISO.hasRationalGermRelation (isoReduced phase) s) ∧
    (∀ r : ℝ,0<r → ∀ phase : Phase,∀ t∈sliceRegion phase r,
      (¬ISO.hasRationalGermRelation (lineSusceptibility phase r) t) ∧
      ∀ J : ℝ,0<J → ¬ISO.hasRationalGermRelation (energySusceptibility phase r J) t) ∧
    ∀ (phase : Phase) (J s : ℝ),0<J → s∈ISO.realInterval (EqualRatio.shortPhase phase) →
      (¬ISO.hasRationalGermRelation (scalarEnergy phase J) (s:ℂ)) ∧
      scalarEnergy phase J (s:ℂ)=energySusceptibility phase 1 J (Real.arsinh s:ℝ) :=
  all_rational_germs_of_fixed_boundaries PhysicalBoundary.manuscript_fixed_ratios

end
end LinIsing.UISDC.PhysicalDifferential
