import IsingCommon.UISDCSpectrumAffineInverse
import IsingCommon.UISDCSpectrumAdjacentFinite

open Filter Asymptotics
open scoped Topology

namespace LinIsing.UISDC.SpectralDisplacement

/-- The inverse-function root evaluated on the adjacent cosine. The coefficient
is expressed with the derivative in the original t coordinate. -/
theorem sampled_negative_inverse {N U : ℂ → ℂ} {t₀ : ℂ}
    (hN : AnalyticAt ℂ N t₀) (hU : AnalyticAt ℂ U t₀) (hu : U t₀ ≠ 0)
    (hzero : N t₀ + U t₀ = 0) (hD : deriv (fun t => N t + U t) t₀ ≠ 0) :
    ∃ roots : ℕ → ℂ, Tendsto roots atTop (𝓝 t₀) ∧
      (fun n : ℕ => roots n - t₀ - (U t₀ / deriv (fun t => N t + U t) t₀) *
        ((Real.pi : ℂ) ^ 2 / (2 * (n : ℂ) ^ 2))) =O[atTop] (fun n : ℕ => (1 / (n : ℝ)) ^ 4) ∧
      ∀ᶠ n : ℕ in atTop, N (roots n) - U (roots n) * (-(Real.cos (Real.pi / n) : ℂ)) = 0 := by
  obtain ⟨ψ, hψ₀, hψ, hdψ, hright⟩ := affine_negative_inverse hN hU hu hzero hD
  let v : ℕ → ℂ := fun n => -(Real.cos (Real.pi / n) : ℂ)
  let roots : ℕ → ℂ := fun n => ψ (v n)
  have hv : Tendsto v atTop (𝓝 (-1)) := by
    simpa only [v, Function.comp_def, Complex.ofReal_neg, Complex.ofReal_one] using
      (Complex.continuous_ofReal.tendsto (-1 : ℝ)).comp adjacent_value_tendsto
  have hroot : Tendsto roots atTop (𝓝 t₀) := by
    simpa [roots, hψ₀, Function.comp_def] using hψ.continuousAt.tendsto.comp hv
  refine ⟨roots, hroot, ?_, hv.eventually hright⟩
  have hk := (SliceSpectrum.analytic_comp_neg_cosine_quartic hψ Real.pi).comp_tendsto
    (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  change (fun n : ℕ => ψ (-(Real.cos (Real.pi * (1 / (n : ℝ))) : ℂ)) - ψ (-1) -
    deriv ψ (-1) * (Real.pi : ℂ) ^ 2 / 2 * ((1 / (n : ℝ) : ℝ) : ℂ) ^ 2)
    =O[atTop] (fun n : ℕ => (1 / (n : ℝ)) ^ 4) at hk
  have he : (fun n : ℕ => ψ (-(Real.cos (Real.pi * (1 / (n : ℝ))) : ℂ)) - ψ (-1) -
      deriv ψ (-1) * (Real.pi : ℂ) ^ 2 / 2 * ((1 / (n : ℝ) : ℝ) : ℂ) ^ 2) =
      (fun n : ℕ => roots n - t₀ - (U t₀ / deriv (fun t => N t + U t) t₀) *
      ((Real.pi : ℂ) ^ 2 / (2 * (n : ℂ) ^ 2))) := by
    funext n
    simp only [v, roots, hψ₀, hdψ, mul_one_div]
    by_cases hn : n = 0
    · subst n
      simp
    · have hnc : (n : ℂ) ≠ 0 := by exact_mod_cast hn
      push_cast
      field_simp [hnc, hD]
  rwa [he] at hk

end LinIsing.UISDC.SpectralDisplacement
