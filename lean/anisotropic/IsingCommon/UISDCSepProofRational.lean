import IsingCommon.UISDCSepProofManuscript
import IsingCommon.ISORationalGerms

/-! UISDC 2690–2700. Transfer the genuine RatFunc coefficient question,
including coefficient poles at the base point, to the cleared polynomial
criterion constructed in the manuscript module. -/
namespace LinIsing.UISDC.SeparantProof
noncomputable section
open Set Filter MvPolynomial
open scoped Topology

theorem manuscript_separant_rational {D : Set ℂ} {f : ℂ→ℂ}
    (hD : IsOpen D) (hc : IsConnected D) (hf : DifferentiableOn ℂ f D)
    (hcollars : ∀ r : ℕ,Targets.denseObstructionCollar D f r) {z : ℂ} (hz : z∈D) :
    ¬ISO.hasRationalGermRelation f z := by
  intro H
  obtain ⟨r,P,hP,hrel⟩:=(ISO.rational_germ_iff_cleared (hf.analyticOnNhd hD z hz)).mp H
  have hj (w : ℂ) : Fin.cases w (fun j : Fin (r+1) => iteratedDeriv j.val f w)=
      ISO.jetArguments r f w := by funext i;induction i using Fin.cases <;> rfl
  exact manuscript_separant D f hD hc hf hcollars z hz r P hP (by simpa only [hj] using hrel)

end
end LinIsing.UISDC.SeparantProof
