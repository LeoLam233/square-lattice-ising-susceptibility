import IsingCommon.UISDCLocalFirstWindingBeta
import IsingCommon.UISDCLocalBetaModelCoefficient

/-! The two nearest oriented physical windings have the same full complex
phase. The comparison is with the manuscript's literal M, including its
B and h branches and every normalization factor. -/
namespace LinIsing.UISDC.Negative
noncomputable section
open Set Filter Complex MeasureTheory
open IsingBulk.AnisoF002.NegativeHT.Angular
open scoped Topology BigOperators

theorem tail_absorbed_by_delta {N J : ℝ} (hN : 1≤N) (hJ : 0<J) (hlog : Real.log J<N) :
    Real.exp (-N^2)≤N/Real.sqrt J := by
  have hs := Real.sqrt_pos.mpr hJ
  have hL : Real.log (Real.sqrt J)≤N^2 := by
    rw [Real.log_sqrt hJ.le]
    nlinarith only [hlog,hN,sq_nonneg (N-1)]
  calc Real.exp (-N^2)≤Real.exp (-Real.log (Real.sqrt J)) := Real.exp_le_exp.mpr (neg_le_neg hL)
       _=1/Real.sqrt J := by rw [Real.exp_neg,Real.exp_log hs,one_div]
       _≤_ := div_le_div_of_nonneg_right hN hs.le

theorem compare_signed_pair {p m z ρ M : ℂ} {P A δ e B : ℝ}
    (hz : z≠0) (hρ : ρ≠0) (hm : m=p) (hmodel : 2*ρ*z=M)
    (hcost : P/‖z‖≤B) (hpos : 0≤A*δ+2*e)
    (herr : ‖p-ρ*z‖≤‖ρ‖*P*(A*δ+2*e)) :
    M≠0 ∧ ∃ E : ℂ,p+m=M*(1+E) ∧ ‖E‖≤B*(A*δ+2*e) := by
  let E := (p-ρ*z)/(ρ*z)
  have hprod := mul_ne_zero hρ hz
  have hΡ : 0<‖ρ‖ := norm_pos_iff.mpr hρ
  have hZ : 0<‖z‖ := norm_pos_iff.mpr hz
  have hM : M≠0 := hmodel ▸ mul_ne_zero (mul_ne_zero (by norm_num) hρ) hz
  refine ⟨hM,E,?_,?_⟩
  · rw [hm,←hmodel]
    dsimp only [E]
    field_simp
    ring
  · rw [show ‖E‖=‖p-ρ*z‖/(‖ρ‖*‖z‖) by dsimp only [E];rw [norm_div,norm_mul]]
    calc _≤‖ρ‖*P*(A*δ+2*e)/(‖ρ‖*‖z‖) := div_le_div_of_nonneg_right herr (mul_nonneg hΡ.le hZ.le)
         _=(P/‖z‖)*(A*δ+2*e) := by field_simp
         _≤_ := mul_le_mul_of_nonneg_right hcost hpos

theorem physical_winding_pair_relative_cutoff {s : ℕ} {F : Family s} (hF : Admissible F) {η : Fin s→ℂ} (hη : η∈parameterSet F) :
    ∃ σ₀>0,∃ κ>0,∃ C>0,∃ D>0,∀ σ∈Ioc (0:ℝ) σ₀,∀ᶠ d : ℕ in atTop, Odd (d+1) → ∃ T : complexPlane (d+1)→ℂ,
      AnalyticOnNhd ℂ T (shapeBall (d+1) σ) ∧
      (∀ v∈windingRegion d σ,windingField F η (complexify v:Fin (d+1)→ℂ) (T (complexify v))=0 ∧ 0<(T (complexify v)).re ∧
        ‖T (complexify v)-saddlePosition F η (complexify v:Fin (d+1)→ℂ)‖≤D/((d+1:ℕ):ℝ)*shapeRemainder (complexify v:Fin (d+1)→ℂ)) ∧
      ∀ j : ℕ,1≤j → let n := d+1
        let N : ℝ := n
        let δ := N/Real.sqrt j
        let p := windingDensity F η j (windingCenter n) T
        let m := windingDensity F η j (-windingCenter n) (fun w => T (-w))
        let U := windingRegion d σ
        let ν := independentMeasure d
        δ≤κ → IntegrableOn p U ν ∧ IntegrableOn m U ν ∧ model F η n j≠0 ∧
          ∃ E : ℂ,(∫ v in U,p v ∂ν)+(∫ v in U,m v ∂ν)=model F η n j*(1+E) ∧
            ‖E‖≤C*(δ+Real.exp (-N^2)) ∧ (Real.log j<N → ‖E‖≤C*δ) := by
  obtain ⟨S,hS,κ,hκ,A,hA,D,hD,h⟩ := physical_first_winding_beta_cutoff hF hη
  obtain ⟨K,hK,hc⟩ := physical_beta_majorant_cost_uniform hF
  let B := Real.exp K
  let C := B*(A+2)
  have hB : 0<B := Real.exp_pos K
  have hC : 0<C := mul_pos hB (by linarith)
  refine ⟨S,hS,min κ (1/4),lt_min hκ (by norm_num),C,hC,D,hD,?_⟩
  intro σ hσ
  have hs : Tendsto (fun d : ℕ => d+1) atTop atTop := tendsto_add_atTop_nat 1
  filter_upwards [h σ hσ,hc,hs.eventually (hessian_real_bounds hF),eventually_ge_atTop (1:ℕ)] with d h hc hh hd
  intro ho
  obtain ⟨T,ha,hr,H⟩ := h ho
  refine ⟨T,ha,hr,?_⟩
  intro j hj
  dsimp only
  intro hsmall
  let n := d+1
  let N : ℝ := n
  let δ := N/Real.sqrt j
  let hess := modelH F η n
  let z := physicalBetaPeriod d j hess
  let P := (physicalBetaPeriod d j (hess.re:ℂ)).re
  let ρ := residueConstant F η n
  let e := Real.exp (-N^2)
  have hN : 1≤N := by dsimp only [N,n];exact_mod_cast Nat.succ_pos d
  have hJ : 0<(j:ℝ) := by exact_mod_cast hj
  have hδ : 0<δ := div_pos (zero_lt_one.trans_le hN) (Real.sqrt_pos.mpr hJ)
  have hε : N^2/(j:ℝ)≤1/16 := by
    have hδ₁ : δ≤1/4 := hsmall.trans (min_le_right _ _)
    have hp := pow_le_pow_left₀ hδ.le hδ₁ 2
    rwa [show δ^2=N^2/(j:ℝ) by dsimp only [δ];rw [div_pow,Real.sq_sqrt hJ.le],show (1/4:ℝ)^2=1/16 by norm_num] at hp
  have hconv : alpha n<(j:ℝ)+1 := by have h₀ := (div_le_iff₀ hJ).mp hε;change (N^2-1)/2<(j:ℝ)+1;linarith
  have hre : 0<hess.re := lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) (hh η hη).1
  have hz : z≠0 := by
    change physicalBetaPeriod d j hess≠0
    rw [physical_beta_split hd j hconv hre]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (betaPrefactor_pos (Nat.succ_pos _) hconv).ne')
      (Complex.cpow_ne_zero_iff.mpr (Or.inl (fun h => hre.ne' (by rw [h];rfl))))
  obtain ⟨L,_,hL,hcost⟩ := hc η hη j hconv
  have hcost' : P/‖z‖≤B := by
    have hlow : 1≤N^2 := by nlinarith only [hN,sq_nonneg (N-1)]
    exact hcost.le.trans (Real.exp_le_exp.mpr (hL.trans (div_le_self hK.le hlow)))
  obtain ⟨⟨hi,hi',hef⟩,hei⟩ := H j hj
  obtain ⟨hM,E,he,hbound⟩ := compare_signed_pair hz (residue_constant_ne_zero hF η (Nat.succ_pos d)) hef
    (doubled_physical_beta_model hF η hd j hconv hre) hcost' (add_nonneg (mul_nonneg hA.le hδ.le) (mul_nonneg (by norm_num) (Real.exp_nonneg _)))
    (hei (hsmall.trans (min_le_left _ _)))
  refine ⟨hi,hi',hM,E,he,?_,?_⟩
  · apply hbound.trans
    change B*(A*δ+2*e)≤B*(A+2)*(δ+e)
    exact (mul_le_mul_of_nonneg_left (by nlinarith only [mul_nonneg hA.le (Real.exp_nonneg (-N^2)),hδ.le] : A*δ+2*e≤(A+2)*(δ+e)) hB.le).trans_eq (by ring)
  · intro hlog
    have ht : e≤δ := tail_absorbed_by_delta hN hJ hlog
    apply hbound.trans
    change B*(A*δ+2*e)≤B*(A+2)*δ
    exact (mul_le_mul_of_nonneg_left (by linarith only [ht] : A*δ+2*e≤(A+2)*δ) hB.le).trans_eq (by ring)

theorem physical_winding_pair_relative {s : ℕ} {F : Family s} (hF : Admissible F) {η : Fin s→ℂ} (hη : η∈parameterSet F) :
    ∃ σ>0,∃ κ>0,∃ C>0,∀ᶠ d : ℕ in atTop, Odd (d+1) → ∃ T : complexPlane (d+1)→ℂ,
      AnalyticOnNhd ℂ T (shapeBall (d+1) σ) ∧
      (∀ v∈windingRegion d σ,windingField F η (complexify v:Fin (d+1)→ℂ) (T (complexify v))=0) ∧
      ∀ j : ℕ,1≤j → let n := d+1
        let N : ℝ := n
        let δ := N/Real.sqrt j
        let p := windingDensity F η j (windingCenter n) T
        let m := windingDensity F η j (-windingCenter n) (fun w => T (-w))
        let U := windingRegion d σ
        let ν := independentMeasure d
        δ≤κ → IntegrableOn p U ν ∧ IntegrableOn m U ν ∧ model F η n j≠0 ∧
          ∃ E : ℂ,(∫ v in U,p v ∂ν)+(∫ v in U,m v ∂ν)=model F η n j*(1+E) ∧
            ‖E‖≤C*(δ+Real.exp (-N^2)) ∧ (Real.log j<N → ‖E‖≤C*δ) := by
  obtain ⟨S,hS,κ,hκ,C,hC,D,hD,h⟩ := physical_winding_pair_relative_cutoff hF hη
  refine ⟨S,hS,κ,hκ,C,hC,?_⟩
  filter_upwards [h S ⟨hS,le_rfl⟩] with d hd
  intro ho
  obtain ⟨T,hT,hr,hM⟩ := hd ho
  exact ⟨T,hT,fun v hv=>(hr v hv).1,hM⟩

end
end LinIsing.UISDC.Negative
