import IsingCommon.UISDCUnequalPhysicalJets
import IsingCommon.UISDCEqualProofPhysicalCollars

/-! Theorem 2.1(vi), all scalar, temperature and energy-field observables
and both integer-order sharp collar estimates. -/
namespace LinIsing.UISDC.FixedJets
noncomputable section
open Set Targets Quantitative

theorem manuscript_finite_physical_jets : finitePhysicalJetsTarget := by
  refine ⟨?_,Radial.Chart.manuscript_equal_s_jets⟩
  intro phase ratio hr order
  by_cases he : ratio=1
  · subst ratio
    exact Radial.Chart.manuscript_equal_temperature_jets phase order
  · exact manuscript_unequal_temperature_jets hr he phase order

theorem manuscript_unified_vi : unifiedVITarget :=
  ⟨Noncollinear.manuscript_noncollinear_budget,EqualRatio.manuscript_isotropic_budget,
    manuscript_finite_physical_jets⟩

end
end LinIsing.UISDC.FixedJets
