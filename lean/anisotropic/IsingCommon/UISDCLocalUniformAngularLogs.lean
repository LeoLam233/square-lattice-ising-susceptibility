import IsingCommon.UISDCLocalUniformSharpScalar
import IsingCommon.UISDCLocalPhysicalAngularLogs

/-! The complete modewise logarithm on a common parameter domain. Real and
complex displacements obey the same squared moment bound at the same pole. -/
namespace LinIsing.UISDC.Negative
noncomputable section
open Set Filter Complex Metric ContinuousLinearMap
open IsingBulk.AnisoF002.Isotropic
open scoped Topology BigOperators

theorem common_even_phase_variation {s : ℕ} {F : Family s} (hF : Admissible F) :
    ∃ r K : ℝ, 0 < r ∧ r ≤ 1 ∧ 0 < K ∧
      ∀ η∈parameterSet F,let g := physicalScalar F η
      AnalyticOnNhd ℂ g (Metric.ball (0, 0) r) ∧
      ∀ τ d t v : ℂ, (τ, d) ∈ Metric.ball (0, 0) r →
        (t, d + v) ∈ Metric.ball (0, 0) r → ‖t - τ‖ ≤ 1 →
        ‖g (t, d + v) - g (τ, d)‖ ≤
          K * (‖t - τ‖ + ‖d‖ * ‖v‖ + ‖v‖ ^ 2) := by
  obtain ⟨s, hs, M, hM, _, _, H⟩ := common_phase_scalar_estimates (physicalScalar F) (scalar_family_angular_box hF)
  let r : ℝ := min s 1
  let K : ℝ := 3*M+1
  have hr : 0 < r := lt_min hs zero_lt_one
  have hrs : Metric.ball (0 : ℂ × ℂ) r ⊆ Metric.ball 0 s :=
    Metric.ball_subset_ball (min_le_left _ _)
  have hr1 : r ≤ 1 := min_le_right _ _
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨r,K,hr,hr1,hK,?_⟩
  intro η hη
  let g := physicalScalar F η
  have heven (z w : ℂ) : g (z,-w)=g (z,w) := edge_dispersion_even _ _ _ _
  obtain ⟨_,hgM,ha,hLip,hQuad⟩ := H η hη
  have ha' : AnalyticOnNhd ℂ g (Metric.ball (0, 0) r) := fun p hp => (ha p (hrs hp)).1
  refine ⟨ha',?_⟩
  intro τ d t v hp hq hu
  have hp0 : (τ, (0 : ℂ)) ∈ Metric.ball (0, 0) r := by
    simpa only [Metric.mem_ball, dist_eq_norm, Prod.mk_sub_mk, sub_zero,
      Prod.norm_def, norm_zero, max_eq_left (norm_nonneg τ)] using
      lt_of_le_of_lt (le_max_left ‖τ‖ ‖d‖)
        (by simpa [Metric.mem_ball, dist_eq_norm, Prod.norm_def] using hp : max ‖τ‖ ‖d‖ < r)
  have hzero := even_phase_angular_derivative_zero (ha' (τ, 0) hp0).differentiableAt heven
  have he : ‖fderiv ℂ g (τ, d) (0, 1)‖ ≤ M * ‖d‖ := by
    have hb := (ContinuousLinearMap.le_opNorm
      (fderiv ℂ g (τ, d) - fderiv ℂ g (τ, 0)) ((0, 1) : ℂ × ℂ))
    simp only [sub_apply, hzero, sub_zero, Prod.norm_def,
      norm_zero, norm_one, zero_le_one, max_eq_right, mul_one] at hb
    exact hb.trans (by simpa [Prod.norm_def] using hLip (τ, 0) (hrs hp0) (τ, d) (hrs hp))
  have hfd : ‖fderiv ℂ g (τ, d)‖ ≤ ‖fderiv ℂ g (0, 0)‖ + M := by
    have hb := norm_le_norm_add_norm_sub (fderiv ℂ g (0, 0)) (fderiv ℂ g (τ, d))
    rw [norm_sub_rev (fderiv ℂ g (0, 0)) (fderiv ℂ g (τ, d))] at hb
    have hl := hLip (0, 0) (Metric.mem_ball_self hs) (τ, d) (hrs hp)
    have hpn : ‖(τ, d) - (0, 0)‖ ≤ 1 :=
      by simpa only [dist_eq_norm] using (Metric.mem_ball.mp hp).le.trans hr1
    have hm := mul_le_mul_of_nonneg_left hpn hM.le
    linarith
  have hc' : ‖fderiv ℂ g (τ, d) (1, 0)‖ ≤ ‖fderiv ℂ g (0, 0)‖ + M := by
    have hh : ‖fderiv ℂ g (τ, d) (1, 0)‖ ≤ ‖fderiv ℂ g (τ, d)‖ := by
      simpa [Prod.norm_def] using (fderiv ℂ g (τ, d)).le_opNorm ((1, 0) : ℂ × ℂ)
    exact hh.trans hfd
  have hd : (t, d + v) - (τ, d) = (t - τ) • ((1, 0) : ℂ × ℂ) + v • ((0, 1) : ℂ × ℂ) := by
    ext <;> simp
  have hlin : ‖fderiv ℂ g (τ, d) ((t, d + v) - (τ, d))‖ ≤
      (‖fderiv ℂ g (0, 0)‖ + M) * ‖t - τ‖ + M * ‖d‖ * ‖v‖ := by
    rw [hd, map_add, map_smul, map_smul]
    exact (norm_add_le _ _).trans (by
      simp only [norm_smul]
      nlinarith [mul_le_mul_of_nonneg_left hc' (norm_nonneg (t - τ)),
        mul_le_mul_of_nonneg_left he (norm_nonneg v)])
  have hnorm : ‖(t, d + v) - (τ, d)‖ ^ 2 ≤ ‖t - τ‖ ^ 2 + ‖v‖ ^ 2 := by
    simp only [Prod.mk_sub_mk, add_sub_cancel_left, Prod.norm_def]
    rcases le_total ‖t - τ‖ ‖v‖ with h | h
    · rw [max_eq_right h]; nlinarith [sq_nonneg ‖t - τ‖]
    · rw [max_eq_left h]; nlinarith [sq_nonneg ‖v‖]
  have hq' := hQuad (τ, d) (hrs hp) (t, d + v) (hrs hq)
  have hrem : ‖g (t, d + v) - g (τ, d) -
      fderiv ℂ g (τ, d) ((t, d + v) - (τ, d))‖ ≤ M * (‖t - τ‖ + ‖v‖ ^ 2) := by
    have hu2 : ‖t - τ‖ ^ 2 ≤ ‖t - τ‖ := by nlinarith [norm_nonneg (t - τ)]
    exact hq'.trans (mul_le_mul_of_nonneg_left (hnorm.trans (by linarith)) hM.le)
  have hsplit := norm_le_norm_add_norm_sub
    (fderiv ℂ g (τ, d) ((t, d + v) - (τ, d))) (g (t, d + v) - g (τ, d))
  rw [norm_sub_rev (fderiv ℂ g (τ, d) ((t, d + v) - (τ, d)))
    (g (t, d + v) - g (τ, d))] at hsplit
  have hK1 : ‖fderiv ℂ g (0, 0)‖ + 2 * M ≤ K := by dsimp [K]; linarith
  have hK2 : M ≤ K := by dsimp [K]; linarith only [hM]
  calc
    ‖g (t, d + v) - g (τ, d)‖ ≤
        (‖fderiv ℂ g (0, 0)‖ + 2 * M) * ‖t - τ‖ + M * (‖d‖ * ‖v‖) + M * ‖v‖ ^ 2 := by
      linarith
    _ ≤ K * ‖t - τ‖ + K * (‖d‖ * ‖v‖) + K * ‖v‖ ^ 2 := by gcongr
    _ = K * (‖t - τ‖ + ‖d‖ * ‖v‖ + ‖v‖ ^ 2) := by ring

theorem common_physical_phase_moment {s : ℕ} {F : Family s} (hF : Admissible F) {L : ℝ} (hL : 0<L) :
    ∃ σ>0, ∃ C>0,∀ᶠ n : ℕ in atTop,∀ η∈parameterSet F,∀ v : Fin n→ℂ,∀ t : ℂ,
      displacementSquare n v<σ → ‖t-(tau n:ℂ)‖≤L*displacementSquare n v/(n:ℝ) →
      windingField F η v t=0 →
      (∑ i,modeError F η t v i)=0 ∧
      (∑ i,‖modeError F η t v i‖^2)≤C*((displacementSquare n v)^2/(n:ℝ)+displacementSquare n v/(n:ℝ)^2+∑ i,‖v i‖^4) ∧
      (∑ i,‖modeError F η t v i‖^2)≤3*C*displacementSquare n v := by
  obtain ⟨R,K,hR,_,hK,H⟩ := common_even_phase_variation hF
  obtain ⟨σ,hσ,hσ₁,hB⟩ := pole_chart_neighborhood hR hL
  let C := 3*K^2*(L^2+Real.pi^2+1)
  have hC : 0<C := by dsimp [C];positivity
  refine ⟨σ,hσ,C,hC,?_⟩
  filter_upwards [hB,eventually_ge_atTop (1:ℕ)] with n hB hn
  intro η hη v t hv hu hroot
  have h := (H η hη).2
  let d := windingCenter n
  let τ : ℂ := tau n
  let Q := displacementSquare n v
  let e := modeError F η t v
  obtain ⟨hc,_,hE,hU⟩ := hB v t hv hu
  have hc₀ : physicalScalar F η (τ,d)=(phase F:ℂ)*I := physical_scalar_center hF η n
  have h₁ (i : Fin n) : ‖e i‖≤K*(‖t-τ‖+‖d‖*‖v i‖+‖v i‖^2) := by
    have hvar := h τ d t (v i) hc (hE i) hU
    rwa [hc₀] at hvar
  have hsum := sum_mode_squares v e (t-τ) d h₁
  have hd : ‖d‖=Real.pi/(n:ℝ) := by
    dsimp [d,windingCenter]
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  rw [hd] at hsum
  have hmain := scaled_mode_squares hn (K:=K) (L:=L) (displacementSquare_nonneg n v) (norm_nonneg _) (Finset.sum_nonneg (fun i _ => by positivity)) hu hsum
  refine ⟨summed_mode_error F η v t hn hroot,hmain,?_⟩
  calc (∑ i,‖e i‖^2)≤C*(Q^2/(n:ℝ)+Q/(n:ℝ)^2+∑ i,‖v i‖^4) := hmain
       _≤C*(3*Q) := mul_le_mul_of_nonneg_left (small_shape_control hn v (hv.le.trans hσ₁)) hC.le
       _=3*C*Q := by ring


theorem common_physical_angular_log {s : ℕ} {F : Family s} (hF : Admissible F) {L : ℝ} (hL : 0<L) :
    ∃ σ>0, ∃ K>0,∀ᶠ n : ℕ in atTop,∀ η∈parameterSet F,∀ v : Fin n→ℂ,∀ t : ℂ,
      displacementSquare n v<σ → ‖t-(tau n:ℂ)‖≤L*displacementSquare n v/(n:ℝ) →
      windingField F η v t=0 →
      let γ := (phase F:ℂ)*I
      let e := modeError F η t v
      angularProduct γ v e=(sinh γ)⁻¹^n*(((1/2:ℂ)^2/(sinh γ)^2)^(n.choose 2))*exp (angularLog γ v e) ∧
      ‖angularLog γ v e‖≤K*(n:ℝ)*displacementSquare n v := by
  let γ := (phase F:ℂ)*I
  have hγ : sinh γ≠0 := by
    dsimp [γ]
    rw [sinh_mul_I,←ofReal_sin]
    exact mul_ne_zero (ofReal_ne_zero.mpr (admissible_sine_pos hF).ne') I_ne_zero
  obtain ⟨r,hr,K,hK,hlog⟩ := scalar_factor_logs hγ
  obtain ⟨S,hS,C,hC,hE⟩ := common_physical_phase_moment hF hL
  let σ := min S (min ((r/4)^2) ((r/2)^2/(3*C)))
  have hσ : 0<σ := lt_min hS (lt_min (by positivity) (by positivity))
  refine ⟨σ,hσ,K*(9*C+4),by positivity,?_⟩
  filter_upwards [hE,eventually_ge_atTop (1:ℕ)] with n hE hn
  intro η hη v t hv hu hroot
  have hE := hE η hη
  let Q := displacementSquare n v
  let e := modeError F η t v
  obtain ⟨hz,_,hm⟩ := hE v t (hv.trans_le (min_le_left _ _)) hu hroot
  have hp := (lt_min_iff.mp (lt_min_iff.mp hv).2)
  have hq := (lt_div_iff₀ (by positivity : 0<3*C)).mp hp.2
  have hie (i : Fin n) : ‖e i‖<r/2 := by
    have h : ‖e i‖^2≤∑ i,‖e i‖^2 := Finset.single_le_sum (fun i (_:i∈Finset.univ) => sq_nonneg ‖e i‖) (Finset.mem_univ i)
    change (∑ i,‖e i‖^2)≤3*C*Q at hm
    change Q*(3*C)<(r/2)^2 at hq
    nlinarith only [h,hm,hq,hr,norm_nonneg (e i)]
  have hiv (i : Fin n) : ‖v i‖<r/4 := by
    have h : ‖v i‖^2≤displacementSquare n v := Finset.single_le_sum (fun j (_:j∈Finset.univ) => sq_nonneg ‖v j‖) (Finset.mem_univ i)
    nlinarith only [h,hp.1,hr,norm_nonneg (v i)]
  have h₁ (i : Fin n) := hlog (e i) (mem_ball_zero_iff.mpr (show ‖e i‖<r by linarith only [hie i,hr]))
  have h₂ (p : Fin n×Fin n) := hlog (v p.1-v p.2) (mem_ball_zero_iff.mpr ((norm_sub_le _ _).trans_lt (by linarith only [hiv p.1,hiv p.2,hr])))
  have h₃ (p : Fin n×Fin n) := hlog ((e p.1+e p.2)/2) (mem_ball_zero_iff.mpr (by
    rw [norm_div,Complex.norm_ofNat,div_lt_iff₀ (by norm_num : (0:ℝ)<2)]
    exact (norm_add_le _ _).trans_lt (by linarith only [hie p.1,hie p.2,hr])))
  refine ⟨angular_product_logs γ v e hγ (fun i => (h₁ i).1) (fun p _ => (h₂ p).2.2.1) (fun p _ => (h₃ p).1),?_⟩
  have hnorm := angular_log_estimate γ v e hK.le hz (fun i => (h₁ i).2.1) (fun p _ => (h₂ p).2.2.2) (fun p _ => (h₃ p).2.1)
  change (∑ i,‖e i‖^2)≤3*C*Q at hm
  change ‖angularLog γ v e‖≤K*(∑ i,‖e i‖^2)+4*K*(n:ℝ)*Q+2*K*(n:ℝ)*(∑ i,‖e i‖^2) at hnorm
  have hnr : 1≤(n:ℝ) := by exact_mod_cast hn
  have Qnon : 0≤Q := displacementSquare_nonneg n v
  have hQn : 3*C*Q≤3*C*(n:ℝ)*Q := by
    have hh := mul_le_mul_of_nonneg_right hnr (mul_nonneg (by positivity : 0≤3*C) Qnon)
    linarith
  apply hnorm.trans
  linarith only [mul_le_mul_of_nonneg_left (hm.trans hQn) hK.le,
    mul_le_mul_of_nonneg_left hm (show 0≤2*K*(n:ℝ) by positivity)]


end
end LinIsing.UISDC.Negative
