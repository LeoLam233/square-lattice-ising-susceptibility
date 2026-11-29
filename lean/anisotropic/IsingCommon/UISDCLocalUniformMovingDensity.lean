import IsingCommon.UISDCLocalUniformRoughDensity
import IsingCommon.UISDCLocalUniformAngularLogs
import IsingCommon.UISDCLocalUniformDerivativeLog
import IsingCommon.UISDCLocalUniformSharpTaylor
import IsingCommon.UISDCLocalMovingDensity

/-! Compact-uniform off-center physical residues at the moving first winding.
The simple coth poles themselves are the prescribed resonant orders. -/
namespace LinIsing.UISDC.Negative
noncomputable section
open Set Filter Complex Metric
open scoped Topology BigOperators

theorem common_physical_anisotropy_log {s : ℕ} {F : Family s} (hF : Admissible F) {V : Set (Fin s→ℂ)} (hV : IsCompact V) (hsub : V⊆parameterSet F) {L : ℝ} (hL : 0<L) :
    ∃ σ>0, ∃ C>0,∀ᶠ n : ℕ in atTop,∀ η∈V,∀ v : Fin n→ℂ,∀ t : ℂ,
      displacementSquare n v<σ → ‖t-(tau n:ℂ)‖≤L*displacementSquare n v/(n:ℝ) →
      ‖anisotropyLog n (chosenLog F.logSheet (F.chart (tau n:ℂ) η)) (chosenLog F.logSheet (F.chart t η))‖≤C*(n:ℝ)*displacementSquare n v := by
  obtain ⟨R,hR,K,hK,H⟩ := uniform_chart_log_two_point hF hV hsub
  obtain ⟨σ,hσ,_,hbox⟩ := pole_chart_neighborhood hR hL
  refine ⟨σ,hσ,K*L/2,by positivity,?_⟩
  filter_upwards [hbox,eventually_ge_atTop (1:ℕ)] with n hh hn
  intro η hη v t hv hu
  let l := fun t : ℂ => chosenLog F.logSheet (F.chart t η)
  have h := (H η hη).2
  obtain ⟨h₁,h₂,_,_⟩ := hh v t hv hu
  have fst {a b : ℂ} (hs : (a,b)∈ball ((0:ℂ),(0:ℂ)) R) : a∈ball 0 R := by
    have hb : max (dist a 0) (dist b 0)<R := by simpa only [mem_ball,Prod.dist_eq] using hs
    exact (le_max_left _ _).trans_lt hb
  have he := (h _ (fst h₁) _ (fst h₂)).trans (mul_le_mul_of_nonneg_left hu hK.le)
  have hnn : (n:ℝ)≠0 := by exact_mod_cast Nat.ne_of_gt hn
  change ‖(n:ℂ)^2*(l t-l (tau n:ℂ))/2‖≤_
  rw [norm_div,norm_mul,norm_pow,Complex.norm_natCast,Complex.norm_ofNat]
  have H := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left he (sq_nonneg (n:ℝ))) (show (0:ℝ)≤2 by norm_num)
  exact H.trans_eq (by field_simp)


theorem common_physical_center_residue {s : ℕ} {F : Family s} (hF : Admissible F)
    {V : Set (Fin s→ℂ)} (hV : IsCompact V) (hsub : V⊆parameterSet F) :
    ∀ᶠ n : ℕ in atTop,∀ η∈V,Odd n →
      actualDividedResidue (phase F) (fun z => F.chart z η) (chosenLog F.logSheet (F.chart (tau n:ℂ) η))
        (tau n:ℂ) (fun _ : Fin n => ((Real.pi/(n:ℝ):ℝ):ℂ))=residueConstant F η n := by
  obtain ⟨u,hu,R,hR,H⟩ := compact_chart_imaginary_margin hF hV hsub
  have hb := IsingBulk.Anisotropic.NegativeDominance.tau_complex_tendsto_zero.eventually (ball_mem_nhds (0:ℂ) hR)
  have hs : (Real.sin (phase F):ℂ)≠0 := ofReal_ne_zero.mpr (admissible_sine_pos hF).ne'
  have hφ := admissible_phase_bounds hF
  filter_upwards [center_gamma_jet hF,hb,eventually_ge_atTop (1:ℕ)] with n hΓ hB hn
  intro η hη ho
  have hi := H η hη (tau n:ℂ) hB
  have hB : F.chart (tau n:ℂ) η≠0 := fun e=>by rw [e,Complex.zero_im] at hi;linarith only [hi,hu]
  let b := F.chart (tau n:ℂ) η
  let l := chosenLog F.logSheet b
  let s : ℂ := Real.sin (phase F)
  let A : ℂ := ((alpha n-1/2:ℝ):ℂ)
  have he : exp ((n:ℂ)^2*l/2)=b*exp (A*l) := by
    rw [←exp_chosenLog F.logSheet (show b≠0 from hB),←Complex.exp_add]
    congr 1
    dsimp only [A,alpha,l]
    push_cast
    ring
  have hexp : 2*n.choose 2=n*(n-1) := by
    have h := twice_pairs_add n
    rw [Nat.mul_sub,Nat.mul_one,←pow_two]
    omega
  have hpow : s^(n^2)=s^(n^2-1)*s := by
    rw [←pow_succ]
    congr 1
    have hn2 : 1≤n^2 := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by omega))
    omega
  have hh := (hΓ η (hsub hη)).deriv
  rw [actualDividedResidue,hh,center_divided_weight hφ.1 hφ.2 _ _ ho,particleNormalization,residueConstant]
  change (-2)*(exp ((n:ℂ)^2*l/2)/((n.factorial:ℂ)*(2*(Real.pi:ℂ))^(n-1))/
     ((2:ℂ)^(2*n.choose 2)*s^(n^2)*I))/(-I*(n:ℂ)*b/s)=
     (-2)*exp (A*l)/((n:ℂ)*(n.factorial:ℂ)*(2*(Real.pi:ℂ))^(n-1)*(2:ℂ)^(n*(n-1))*s^(n^2-1))
  rw [he,hexp,hpow]
  have hbb : b≠0 := hB
  have hss : s≠0 := hs
  have hnn : (n:ℂ)≠0 := by exact_mod_cast (by omega : n≠0)
  field_simp [hbb,hss,hnn]
  ring_nf
  rw [I_sq]
  ring


theorem common_physical_residue_log {s : ℕ} {F : Family s} (hF : Admissible F) {V : Set (Fin s→ℂ)} (hV : IsCompact V) (hsub : V⊆parameterSet F) {L : ℝ} (hL : 0<L) :
    ∃ σ>0, ∃ C>0,∀ᶠ n : ℕ in atTop,∀ η∈V,Odd n → ∀ v : Fin n→ℂ,∀ t : ℂ,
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
  obtain ⟨S₁,hS₁,K₁,hK₁,h₁⟩ := common_physical_angular_log hF hL
  obtain ⟨S₂,hS₂,K₂,hK₂,h₂⟩ := common_physical_anisotropy_log hF hV hsub hL
  obtain ⟨S₃,hS₃,K₃,hK₃,h₃⟩ := common_physical_derivative_log hF hL
  refine ⟨min S₁ (min S₂ S₃),lt_min hS₁ (lt_min hS₂ hS₃),K₁+K₂+K₃,by positivity,?_⟩
  filter_upwards [h₁,h₂,h₃,common_physical_center_residue hF hV hsub,eventually_ge_atTop (1:ℕ)] with n h₁ h₂ h₃ hcent hn
  intro η hη hodd v t hsum hv hu hroot
  have h₁ := h₁ η (hsub hη)
  have h₂ := h₂ η hη
  have h₃ := h₃ η (hsub hη)
  have hcent := hcent η hη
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


theorem common_physical_moving_density {s : ℕ} {F : Family s} (hF : Admissible F) {V : Set (Fin s→ℂ)} (hV : IsCompact V) (hsub : V⊆parameterSet F) :
    ∃ r>0,∃ σ>0,∃ L>0,∃ C>0,∃ D>0,∀ᶠ n : ℕ in atTop,∀ η∈V,Odd n → ∃ T : complexPlane n→ℂ,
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
  obtain ⟨r,hr,S,hS,L,hL,C,hC,hT⟩ := common_sharp_moving_pole hF
  obtain ⟨S',hS',D,hD,hρ⟩ := common_physical_residue_log hF hV hsub hL
  refine ⟨r,hr,min S S',lt_min hS hS',L,hL,C,hC,D,hD,?_⟩
  filter_upwards [hT,hρ] with n hT hρ
  intro η hη ho
  have hT := hT η (hsub hη)
  have hρ := hρ η hη
  obtain ⟨T,hA,hT⟩ := hT
  have hsub : shapeBall n (min S S') ⊆ shapeBall n S := fun v hv => (show displacementSquare n v<min S S' from hv).trans_le (min_le_left _ _)
  refine ⟨T,hA.mono hsub,?_⟩
  intro v hv
  obtain ⟨h₁,h₂,_,h₄,h₅,h₆⟩ := hT v (hsub hv)
  obtain ⟨h₃,hd,hraw,hlog⟩ := hρ ho v (T v) v.property ((show displacementSquare n v<min S S' from hv).trans_le (min_le_right _ _)) h₄ h₂
  exact ⟨h₁,h₂,h₃,h₄,h₅,hd,hraw,hlog,h₆⟩


end
end LinIsing.UISDC.Negative
