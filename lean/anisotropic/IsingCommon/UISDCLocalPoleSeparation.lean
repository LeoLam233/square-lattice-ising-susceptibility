import IsingCommon.UISDCLocalRealWinding

/-! Separation of the original moving pole from the inward side and
relative control by the positive real quadratic comparison denominator. -/
namespace LinIsing.UISDC.Negative
noncomputable section
open Set Filter Complex Metric
open IsingBulk.AnisoF002.NegativeHT.Angular
open scoped Topology BigOperators

theorem real_pole_separation {s : ℕ} {F : Family s} (hF : Admissible F) {η : Fin s→ℂ} (hη : η∈parameterSet F) :
    ∃ r>0, ∃ σ>0, ∀ᶠ d : ℕ in atTop,∃ T : complexPlane (d+1)→ℂ,
      AnalyticOnNhd ℂ T (shapeBall (d+1) σ) ∧
      ∀ v : constrainedPlane d, ‖v‖^2<σ →
        let n := d+1
        let w := complexify v
        let a := (modelH F η n).re
        let D := positiveDen F η v
        let t₀ := saddlePosition F η (w:Fin n→ℂ)
        T w∈ball (tau n:ℂ) r ∧ windingField F η (w:Fin n→ℂ) (T w)=0 ∧
        deriv (windingField F η (w:Fin n→ℂ)) (T w)≠0 ∧
        ‖T w-t₀‖≤a*‖v‖^2/(8*(n:ℝ)) ∧ D≤‖t₀‖ ∧ ‖T w-t₀‖≤D/4 ∧
        tau n+a*‖v‖^2/(4*(n:ℝ))≤(T w).re ∧ 0<(T w).re ∧
        ∀ z∈closedBall (tau n:ℂ) r,windingField F η (w:Fin n→ℂ) z=0 → z=T w := by
  obtain ⟨r,hr,S,hS,_,_,C,hC,hP⟩ := physical_sharp_moving_pole hF hη
  let σ := min S (min 1 (1/(64*C)))
  have hσ : 0<σ := lt_min hS (lt_min zero_lt_one (by positivity))
  have hσ₁ : σ≤1 := (min_le_right _ _).trans (min_le_left _ _)
  have hσ₂ : σ≤1/(64*C) := (min_le_right _ _).trans (min_le_right _ _)
  have hs := (le_div_iff₀ (by positivity : 0<64*C)).mp hσ₂
  obtain ⟨N,hN⟩ := exists_nat_gt (32*C)
  have hsucc : Tendsto (fun d : ℕ => d+1) atTop atTop := tendsto_add_atTop_nat 1
  refine ⟨r,hr,σ,hσ,?_⟩
  filter_upwards [hsucc.eventually hP,hsucc.eventually (hessian_real_bounds hF),hsucc.eventually (eventually_ge_atTop N)] with d hp ha hnN
  let n := d+1
  have hn : 0<n := Nat.succ_pos d
  have hn' : 0<(n:ℝ) := by exact_mod_cast hn
  have hnR : (N:ℝ)≤(n:ℝ) := by exact_mod_cast hnN
  have hcdiv : C/(n:ℝ)≤1/32 := (div_le_iff₀ hn').mpr (by linarith)
  have hcost : C*((n:ℝ)⁻¹+2*σ)≤1/16 := by
    rw [mul_add,←div_eq_mul_inv]
    linarith
  have hH := (ha η hη).1
  have hτ : 0<tau n := IsingBulk.Anisotropic.NegativeDominance.tau_pos n hn
  obtain ⟨T,hT,hB⟩ := hp
  have hsub : shapeBall n σ ⊆ shapeBall n S := fun v hv => (show displacementSquare n v<σ from hv).trans_le (min_le_left _ _)
  refine ⟨T,hT.mono hsub,?_⟩
  intro v hv
  let w := complexify v
  let a := (modelH F η n).re
  let Q := ‖v‖^2
  let t₀ := saddlePosition F η (w:Fin n→ℂ)
  have hQ : 0≤Q := sq_nonneg _
  have hQ' : displacementSquare n w=Q := (complexify_square v).2
  have hmem : displacementSquare n w<σ := hQ'.symm ▸ hv
  obtain ⟨hTr,hZ,hD,_,hR,hu⟩ := hB w (hsub hmem)
  have hsep := hR.trans (mul_le_mul_of_nonneg_left (shape_remainder_reduction hn (w:Fin n→ℂ) hmem hσ₁) (div_nonneg hC.le hn'.le))
  rw [hQ'] at hsep
  have hα : (1/2:ℝ)≤a := hH
  have haQ := mul_nonneg (show 0≤a by linarith) hQ
  have hsmall : ‖T w-t₀‖≤a*Q/(8*(n:ℝ)) := by
    apply hsep.trans
    calc C/(n:ℝ)*(Q*((n:ℝ)⁻¹+2*σ))=(C*((n:ℝ)⁻¹+2*σ))*Q/(n:ℝ) := by ring
         _≤(1/16)*Q/(n:ℝ) := by gcongr
         _≤a*Q/(8*(n:ℝ)) := by
           have hh := mul_le_mul_of_nonneg_right hα hQ
           field_simp [hn'.ne']
           linarith
  have hRe : t₀.re=tau n+a*Q/(2*(n:ℝ)) := physical_model_real_part F η v
  have hbase := (Complex.abs_re_le_norm (T w-t₀)).trans hsmall
  rw [Complex.sub_re,hRe] at hbase
  have hlo := (abs_le.mp hbase).1
  have hqpos : 0≤a*Q/(n:ℝ) := div_nonneg haQ hn'.le
  have hdiv (k : ℝ) : a*Q/(k*(n:ℝ))=(a*Q/(n:ℝ))/k := by rw [div_div,mul_comm k]
  rw [hdiv 2,hdiv 8] at hlo
  have hb : tau n+a*Q/(4*(n:ℝ))≤(T w).re := by rw [hdiv];linarith only [hlo,hqpos]
  have hD₀ : positiveDen F η v≤‖t₀‖ := (physical_model_real_part F η v).symm.trans_le (Complex.re_le_norm _)
  have hsmall' : ‖T w-t₀‖≤positiveDen F η v/4 := by
    change _≤(tau n+a*Q/(2*(n:ℝ)))/4
    rw [hdiv 2]
    have h₈ := hsmall.trans_eq (hdiv 8)
    linarith only [h₈,hτ]
  exact ⟨hTr,hZ,hD,hsmall,hD₀,hsmall',hb,lt_of_lt_of_le (by positivity) hb,hu⟩

end
end LinIsing.UISDC.Negative
