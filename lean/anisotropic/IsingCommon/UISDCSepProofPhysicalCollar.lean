import IsingCommon.UISDCSepProofRational
import IsingCommon.UISDCEqualProofPhysicalCollars

/-! UISDC 2690–2738. The original full-side finite-jet arcs combine
with the actual accumulating-component obstruction. The open coordinate
image identifies the restricted physical germ even under the
manuscript's componentwise convention. -/
namespace LinIsing.UISDC.SeparantProof
noncomputable section
open Set Filter Complex Metric Targets
open scoped Topology
set_option maxHeartbeats 750000

theorem extension_of_open_restriction {D V : Set ℂ} {f : ℂ→ℂ} {q : ℂ}
    (hv : IsOpen V) (hq : q∈V) (h : Extends (D∩V) f q) : Extends D f q := by
  obtain ⟨U,hU,hqU,G,hG,z,hz,hcl,hEq⟩:=h
  have he : D∩(V∩U)=(D∩V)∩U:=(Set.inter_assoc ..).symm
  refine ⟨V∩U,hv.inter hU,⟨hq,hqU⟩,G,hG.mono inter_subset_right,z,?_,?_,?_⟩
  all_goals rwa [he]

theorem obstruction_collar_of_jets {D : Set ℂ} {f : ℂ→ℂ} (hN : naturalBoundary D f) {r : ℕ}
    (hJ : Quantitative.circleArcJets f D r) : denseObstructionCollar D f r := by
  obtain ⟨a,ha,ψ,hA,hI,hder,hV,hinside,hfront,hj⟩:=hJ
  let U:=ball (0:ℂ) a
  let V:=ψ '' U
  have hin : ψ '' upperHalf U=D∩V:=hinside
  have hfr : ψ '' realArc U=frontier D∩V:=hfront
  refine ⟨a,ha,ψ,hA,hI,hder,?_,⟨V,hV,hfr⟩,hj,?_⟩
  · rw [hin];exact inter_subset_left
  · intro q hq
    apply subset_closure
    refine ⟨hq,?_⟩
    obtain ⟨hb,hv⟩:=hfr ▸ hq
    rw [hin]
    exact fun he => hN q hb (extension_of_open_restriction hV hv he)

theorem differential_at_of_physical_arcs {D : Set ℂ} {f : ℂ→ℂ} (ho : IsOpen D) (hc : IsConnected D)
    (hf : DifferentiableOn ℂ f D) (hN : naturalBoundary D f)
    (hj : ∀ r : ℕ,Quantitative.circleArcJets f D r) {q : ℂ} (hq : q∈D) :
    differentialTranscendentalAt f q ∧ ¬ISO.hasRationalGermRelation f q := by
  let H:=fun r => obstruction_collar_of_jets hN (hj r)
  exact ⟨manuscript_separant D f ho hc hf H q hq,manuscript_separant_rational ho hc hf H hq⟩

end
end LinIsing.UISDC.SeparantProof
