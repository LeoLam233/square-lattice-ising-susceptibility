import IsingCommon.UISDCLocalModeMoments

/-! At the genuine moving pole, the physical temperature and winding
scales yield the refined modewise square expectation, uniformly in n. -/
namespace LinIsing.UISDC.Negative
noncomputable section
open Set Filter Complex Metric
open scoped Topology BigOperators

theorem physical_phase_moment {s : ℕ} {F : Family s} (hF : Admissible F) {η : Fin s→ℂ}
    (hη : η∈parameterSet F) {L : ℝ} (hL : 0<L) :
    ∃ σ>0, ∃ C>0,∀ᶠ n : ℕ in atTop,∀ v : Fin n→ℂ,∀ t : ℂ,
      displacementSquare n v<σ → ‖t-(tau n:ℂ)‖≤L*displacementSquare n v/(n:ℝ) →
      windingField F η v t=0 →
      (∑ i,modeError F η t v i)=0 ∧
      (∑ i,‖modeError F η t v i‖^2)≤C*((displacementSquare n v)^2/(n:ℝ)+displacementSquare n v/(n:ℝ)^2+∑ i,‖v i‖^4) ∧
      (∑ i,‖modeError F η t v i‖^2)≤3*C*displacementSquare n v := by
  let g := physicalScalar F η
  have heven (t q : ℂ) : g (t,-q)=g (t,q) := edge_dispersion_even _ _ _ _
  obtain ⟨R,K,hR,_,hK,_,h⟩ := exists_uniform_even_phase_variation (physical_scalar_origin hF hη).1 (physical_origin_slope_ne hF hη) heven
  obtain ⟨σ,hσ,hσ₁,hB⟩ := pole_chart_neighborhood hR hL
  let C := 3*K^2*(L^2+Real.pi^2+1)
  have hC : 0<C := by dsimp [C];positivity
  refine ⟨σ,hσ,C,hC,?_⟩
  filter_upwards [hB,eventually_ge_atTop (1:ℕ)] with n hB hn
  intro v t hv hu hroot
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

end
end LinIsing.UISDC.Negative
