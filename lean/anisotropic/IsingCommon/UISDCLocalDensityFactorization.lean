import IsingCommon.UISDCLocalPhysicalAngularLogs
import IsingCommon.UISDCLocalDerivativeLog
import IsingCommon.UISDCLocalAnisotropyLog
import IsingCommon.UISDCLocalResidueCenter

/-! Source 2381–2405. The true signed physical density is divided by
the full Vandermonde and its genuine temperature derivative. Each
logarithm is the explicit branch normalized by the center value. -/
namespace LinIsing.UISDC.Negative
noncomputable section
open Set Filter Complex Metric
open IsingBulk.AnisoF002.Isotropic
open scoped Topology BigOperators

def residueLog {s n : ℕ} (F : Family s) (η : Fin s→ℂ) (t : ℂ) (v : Fin n→ℂ) : ℂ :=
  anisotropyLog n (chosenLog F.logSheet (F.chart (tau n:ℂ) η)) (chosenLog F.logSheet (F.chart t η))+
    angularLog ((phase F:ℂ)*I) v (modeError F η t v)-log (derivativeRatio F η t v)

theorem divided_weight_angular_product {s n : ℕ} (F : Family s) (η : Fin s→ℂ) (t l : ℂ) (v : Fin n→ℂ) :
    edgeDividedWeight (phase F) (fun z => F.chart z η) l t (fun i => windingCenter n+v i)=
      particleNormalization n l*angularProduct ((phase F:ℂ)*I) v (modeError F η t v) := by
  let γ := (phase F:ℂ)*I
  let d := windingCenter n
  let e := modeError F η t v
  let g := fun i => edgeDispersion (phase F) (fun z => F.chart z η) t (d+v i)
  have he (i : Fin n) : g i=γ+e i := by dsimp [g,γ,e,modeError,physicalScalar];ring
  have hp (i j:Fin n) : (g i+g j)/2=γ+(e i+e j)/2 := by rw [he,he];ring
  have hd (i j:Fin n) : (d+v i)-(d+v j)=v i-v j := by ring
  change particleNormalization n l*(∏ i,(sinh (g i))⁻¹)*
      (∏ p∈indexPairs n,sineHalfDiv ((d+v p.1)-(d+v p.2))^2/sinh ((g p.1+g p.2)/2)^2)=_
  simp_rw [hd,hp,he]
  unfold angularProduct
  ring

theorem center_angular_product {s n : ℕ} {F : Family s} (hF : Admissible F) (η : Fin s→ℂ) (l : ℂ) :
    let γ := (phase F:ℂ)*I
    edgeDividedWeight (phase F) (fun z => F.chart z η) l (tau n:ℂ) (fun _ : Fin n => windingCenter n)=
      particleNormalization n l*((sinh γ)⁻¹^n*(((1/2:ℂ)^2/(sinh γ)^2)^(n.choose 2))) := by
  let γ := (phase F:ℂ)*I
  let d := windingCenter n
  have h : edgeDispersion (phase F) (fun z => F.chart z η) (tau n:ℂ) d=γ := physical_scalar_center hF η n
  change particleNormalization n l*(∏ _ : Fin n,(sinh (edgeDispersion _ _ _ d))⁻¹)*
      (∏ _∈indexPairs n,sineHalfDiv (d-d)^2/sinh ((edgeDispersion _ _ _ d+edgeDispersion _ _ _ d)/2)^2)=_
  simp only [h,sub_self,sineHalfDiv_zero,show (γ+γ)/2=γ by ring,Finset.prod_const,Finset.card_univ,Fintype.card_fin,card_indexPairs]
  ring

theorem derivative_ratio_center {s n : ℕ} (F : Family s) (η : Fin s→ℂ) (t : ℂ) :
    windingDerivative F η t (0:Fin n→ℂ)=deriv (fun z => edgeGamma (phase F) (fun z => F.chart z η) z (fun _ : Fin n => windingCenter n)) t := by
  simp only [windingDerivative,Pi.zero_apply,add_zero]

theorem signed_quotient_exp {A G A₀ G₀ X Y : ℂ} (hG : G≠0) (hG₀ : G₀≠0)
    (hA : A=A₀*exp X) (hY : exp Y=G/G₀) :
    (-2)*A/G=((-2)*A₀/G₀)*exp (X-Y) := by
  rw [hA,Complex.exp_sub,hY]
  field_simp

theorem physical_residue_log_at_root {s : ℕ} {F : Family s} (hF : Admissible F) {η : Fin s→ℂ}
    (hη : η∈parameterSet F) {L : ℝ} (hL : 0<L) :
    ∃ σ>0, ∃ C>0,∀ᶠ n : ℕ in atTop,Odd n → ∀ v : Fin n→ℂ,∀ t : ℂ,
      (∑ i,v i)=0 → displacementSquare n v<σ → ‖t-(tau n:ℂ)‖≤L*displacementSquare n v/(n:ℝ) →
      windingField F η v t=0 →
      let φ := phase F
      let B := fun z : ℂ => F.chart z η
      let l := fun z : ℂ => chosenLog F.logSheet (B z)
      let q := fun i => windingCenter n+v i
      let E := residueLog F η t v
      windingDerivative F η t v≠0 ∧ actualDividedResidue φ B (l t) t q=residueConstant F η n*exp E ∧
      (-2)*edgeWeight φ B (l t) t q/windingDerivative F η t v=residueConstant F η n*edgeVandermonde q*exp E ∧
      ‖E‖≤C*(n:ℝ)*displacementSquare n v := by
  obtain ⟨S₁,hS₁,K₁,hK₁,h₁⟩ := physical_angular_log hF hη hL
  obtain ⟨S₂,hS₂,K₂,hK₂,h₂⟩ := physical_anisotropy_log hF hη hL
  obtain ⟨S₃,hS₃,K₃,hK₃,h₃⟩ := physical_derivative_log hF hη hL
  refine ⟨min S₁ (min S₂ S₃),lt_min hS₁ (lt_min hS₂ hS₃),K₁+K₂+K₃,by positivity,?_⟩
  filter_upwards [h₁,h₂,h₃,physical_center_residue hF hη,eventually_ge_atTop (1:ℕ)] with n h₁ h₂ h₃ hcent hn
  intro hodd v t hsum hv hu hroot
  let φ := phase F
  let γ := (φ:ℂ)*I
  let B := fun z : ℂ => F.chart z η
  let l := fun z : ℂ => chosenLog F.logSheet (B z)
  let q := fun i => windingCenter n+v i
  let q₀ := fun _ : Fin n => windingCenter n
  let τ : ℂ := tau n
  let e := modeError F η t v
  let U := anisotropyLog n (l τ) (l t)
  let V := angularLog γ v e
  let W := log (derivativeRatio F η t v)
  obtain ⟨hA,hV⟩ := h₁ v t (hv.trans_le (min_le_left _ _)) hu hroot
  have hU := h₂ v t (hv.trans_le ((min_le_right _ _).trans (min_le_left _ _))) hu
  obtain ⟨hD,hDt,hW,hWn⟩ := h₃ v t hsum (hv.trans_le ((min_le_right _ _).trans (min_le_right _ _))) hu
  have hnum : edgeDividedWeight φ B (l t) t q=edgeDividedWeight φ B (l τ) τ q₀*exp (U+V) := by
    rw [divided_weight_angular_product F η t (l t) v,center_angular_product hF η (l τ),hA,normalization_log n (l τ) (l t),Complex.exp_add]
    ring
  have hquot := signed_quotient_exp hDt hD hnum hW
  rw [derivative_ratio_center F η τ] at hquot
  change actualDividedResidue φ B (l t) t q=actualDividedResidue φ B (l τ) τ q₀*exp (residueLog F η t v) at hquot
  have hcenter : actualDividedResidue φ B (l τ) τ q₀=residueConstant F η n := hcent hodd
  rw [hcenter] at hquot
  refine ⟨hDt,hquot,?_,?_⟩
  · rw [raw_weight_factor]
    change (-2)*(edgeVandermonde q*edgeDividedWeight φ B (l t) t q)/windingDerivative F η t v=_
    calc _=edgeVandermonde q*actualDividedResidue φ B (l t) t q := by unfold actualDividedResidue windingDerivative;ring
         _=_ := by rw [hquot];ring
  · change ‖U+V-W‖≤_
    have hnorm := (norm_sub_le (U+V) W).trans (add_le_add (norm_add_le U V) (le_refl ‖W‖))
    change ‖U‖≤_ at hU
    change ‖V‖≤_ at hV
    change ‖W‖≤_ at hWn
    let Q := displacementSquare n v
    have Qnon := displacementSquare_nonneg n v
    have hnr : 1≤(n:ℝ) := by exact_mod_cast hn
    have hw := hWn.trans ((div_le_self (mul_nonneg hK₃.le Qnon) hnr).trans
      (show K₃*Q≤K₃*(n:ℝ)*Q by
        have H := mul_le_mul_of_nonneg_right hnr (mul_nonneg hK₃.le Qnon)
        dsimp only [Q]
        linarith))
    linarith only [hnorm,hU,hV,hw]

end
end LinIsing.UISDC.Negative
