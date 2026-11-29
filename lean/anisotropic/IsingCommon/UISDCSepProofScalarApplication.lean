import IsingCommon.UISDCSepProofPhysicalCollar
import IsingCommon.UISDCEqualProofScalarBoundary

/-! UISDC 2690–2738. Every equal-coupling normalized disk or exterior
germ, and every germ in the two physical temperature sheets with its
energy-field multiplier, is differentially transcendental. -/
namespace LinIsing.UISDC.SeparantProof
noncomputable section
open Set Filter Complex Targets Radial.Chart EqualRatio
open scoped Topology
set_option maxHeartbeats 800000

theorem manuscript_equal_scalar_germs (p : Phase) {s : ℂ} (hs : s∈if p=.high then disk else exterior) :
    differentialTranscendentalAt (isoReduced p) s ∧ ¬ISO.hasRationalGermRelation (isoReduced p) s := by
  have hd : (if p=.high then disk else exterior)=scalarDomain p:=by cases p <;> rfl
  have hc : IsConnected (scalarDomain p):=by
    unfold scalarDomain
    rw [←physical_scalar_image]
    exact (Lines.slice_topology one_pos p).1.image _ continuous_sinh.continuousOn
  rw [hd] at hs
  exact differential_at_of_physical_arcs (D:=scalarDomain p) (equal_scalar_open _) hc (physical_equal_forms p).1.differentiableOn
    (manuscript_equal_scalar_boundary p) (fun r => by have H:=manuscript_equal_s_jets p r;rw [hd] at H;exact H) hs

end
end LinIsing.UISDC.SeparantProof
