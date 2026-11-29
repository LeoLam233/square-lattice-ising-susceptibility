import IsingCommon.UISDCLocalModeMoments

/-! The prescribed anisotropy branch contributes its actual n²/2
log increment and is controlled by the genuine pole displacement. -/
namespace LinIsing.UISDC.Negative
noncomputable section
open Set Filter Complex Metric
open scoped Topology BigOperators

def anisotropyLog (n : ℕ) (l₀ l : ℂ) := (n:ℂ)^2*(l-l₀)/2

theorem normalization_log (n : ℕ) (l₀ l : ℂ) :
    particleNormalization n l=particleNormalization n l₀*exp (anisotropyLog n l₀ l) := by
  unfold particleNormalization anisotropyLog
  rw [div_mul_eq_mul_div,←Complex.exp_add]
  congr 2
  ring

theorem physical_anisotropy_log {s : ℕ} {F : Family s} (hF : Admissible F) {η : Fin s→ℂ}
    (hη : η∈parameterSet F) {L : ℝ} (hL : 0<L) :
    ∃ σ>0, ∃ C>0,∀ᶠ n : ℕ in atTop,∀ v : Fin n→ℂ,∀ t : ℂ,
      displacementSquare n v<σ → ‖t-(tau n:ℂ)‖≤L*displacementSquare n v/(n:ℝ) →
      ‖anisotropyLog n (chosenLog F.logSheet (F.chart (tau n:ℂ) η)) (chosenLog F.logSheet (F.chart t η))‖≤C*(n:ℝ)*displacementSquare n v := by
  let l := fun t : ℂ => chosenLog F.logSheet (F.chart t η)
  have ha : AnalyticAt ℂ l 0 := ((admissible_chart_analytic hF hη).clog (admissible_chart_slit hF hη)).add analyticAt_const
  obtain ⟨R,K,hR,hK,_,h⟩ := analytic_scalar_lipschitz_ball ha
  obtain ⟨σ,hσ,_,hbox⟩ := pole_chart_neighborhood hR hL
  refine ⟨σ,hσ,K*L/2,by positivity,?_⟩
  filter_upwards [hbox,eventually_ge_atTop (1:ℕ)] with n hh hn
  intro v t hv hu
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

end
end LinIsing.UISDC.Negative
