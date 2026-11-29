import IsingCommon.UISDCManuscriptCover
import IsingCommon.UISDCEqualOnsite
import IsingCommon.UISDCEqualProofScalarBoundary

/-! Main theorem (v). The original low-temperature onsite ONGP
normalization is the sole published input in this specialization. -/
namespace LinIsing.UISDC.EqualRatio
noncomputable section
open Set Targets Radial.Chart

theorem normalized_diagonal_phase (p : Phase) :
    let D:=if p=.high then disk else exterior
    DifferentiableOn ℂ (isoReduced p) D ∧ naturalBoundary D (isoReduced p) ∧
      (∀ t∈sliceRegion p 1,lineSusceptibility p 1 t=isoReduced p (Complex.sinh t)) ∧
      ∀ J : ℝ,0<J → ∀ t∈sliceRegion p 1,energySusceptibility p 1 J t=t/(2*(J:ℂ))*isoReduced p (Complex.sinh t) := by
  intro D
  have HE : D=scalarDomain p:=by cases p <;> rfl
  rw [HE]
  have H:=physical_equal_forms p
  exact ⟨H.1.differentiableOn,manuscript_equal_scalar_boundary p,H.2.1,fun J _ => H.2.2 J⟩

theorem real_diagonal_origin (K : ℝ) :
    realConnected .low K K (0,0)=1-(1-(Real.sinh (2*K)^4)⁻¹)^(1/4:ℝ) := by
  rw [onsite_subtraction]
  simp only [realSquaredMagnetization]
  rw [show (Real.sinh (2*K)*Real.sinh (2*K))^2=Real.sinh (2*K)^4 by ring]

theorem equal_couplings (input : External.publishedONGP) : equalCouplingsTarget := by
  obtain ⟨hs,_,hbij,hhol,hinv,hcov⟩:=manuscript_equal_cover
  refine ⟨hs,hbij,hhol,hinv,hcov,normalized_diagonal_phase,?_,manuscript_low_onsite input,fun K _ => real_diagonal_origin K⟩
  simpa only [isoReduced,ite_true] using physical_high_origin

end
end LinIsing.UISDC.EqualRatio
