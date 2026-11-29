import IsingCommon.UISDCLocalDensityFactorization

/-! The normalized density identity is realized on the actual holomorphic
Rouché branch. No pole position or density estimate is supplied as input. -/
namespace LinIsing.UISDC.Negative
noncomputable section
open Set Filter Complex Metric
open scoped Topology BigOperators

theorem physical_moving_density {s : ℕ} {F : Family s} (hF : Admissible F) {η : Fin s→ℂ} (hη : η∈parameterSet F) :
    ∃ r>0,∃ σ>0,∃ L>0,∃ C>0,∃ D>0,∀ᶠ n : ℕ in atTop,Odd n → ∃ T : complexPlane n→ℂ,
      AnalyticOnNhd ℂ T (shapeBall n σ) ∧ ∀ v∈shapeBall n σ,
      let w : Fin n→ℂ := v
      let t := T v
      let q := fun i => windingCenter n+w i
      let B := fun z : ℂ => F.chart z η
      let l := chosenLog F.logSheet (B t)
      t∈ball (tau n:ℂ) r ∧ windingField F η w t=0 ∧ windingDerivative F η t w≠0 ∧
      ‖t-(tau n:ℂ)‖≤L*displacementSquare n w/(n:ℝ) ∧
      ‖t-saddlePosition F η w‖≤(C/(n:ℝ))*shapeRemainder w ∧
      actualDividedResidue (phase F) B l t q=residueConstant F η n*exp (residueLog F η t w) ∧
      (-2)*edgeWeight (phase F) B l t q/windingDerivative F η t w=
        residueConstant F η n*edgeVandermonde q*exp (residueLog F η t w) ∧
      ‖residueLog F η t w‖≤D*(n:ℝ)*displacementSquare n w ∧
      ∀ z∈closedBall (tau n:ℂ) r,windingField F η w z=0 → z=t := by
  obtain ⟨r,hr,S,hS,L,hL,C,hC,hT⟩ := physical_sharp_moving_pole hF hη
  obtain ⟨S',hS',D,hD,hρ⟩ := physical_residue_log_at_root hF hη hL
  refine ⟨r,hr,min S S',lt_min hS hS',L,hL,C,hC,D,hD,?_⟩
  filter_upwards [hT,hρ] with n hT hρ
  intro ho
  obtain ⟨T,hA,hT⟩ := hT
  have hsub : shapeBall n (min S S') ⊆ shapeBall n S := fun v hv => (show displacementSquare n v<min S S' from hv).trans_le (min_le_left _ _)
  refine ⟨T,hA.mono hsub,?_⟩
  intro v hv
  obtain ⟨h₁,h₂,_,h₄,h₅,h₆⟩ := hT v (hsub hv)
  obtain ⟨h₃,hd,hraw,hlog⟩ := hρ ho v (T v) v.property ((show displacementSquare n v<min S S' from hv).trans_le (min_le_right _ _)) h₄ h₂
  exact ⟨h₁,h₂,h₃,h₄,h₅,hd,hraw,hlog,h₆⟩

end
end LinIsing.UISDC.Negative
