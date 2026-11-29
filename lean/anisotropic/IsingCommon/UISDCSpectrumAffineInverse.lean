import IsingCommon.UISDCSpectrumTaylor
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic

open Filter
open scoped Topology

namespace LinIsing.UISDC.SpectralDisplacement

/-- Solve N(t)-U(t)v=0 near v=-1 and compute the derivative of the physical
root from the derivative with respect to t. -/
theorem affine_negative_inverse {N U : ℂ → ℂ} {t₀ : ℂ}
    (hN : AnalyticAt ℂ N t₀) (hU : AnalyticAt ℂ U t₀) (hu : U t₀ ≠ 0)
    (hzero : N t₀ + U t₀ = 0) (hD : deriv (fun t => N t + U t) t₀ ≠ 0) :
    ∃ ψ : ℂ → ℂ, ψ (-1) = t₀ ∧ AnalyticAt ℂ ψ (-1) ∧
      deriv ψ (-1) = U t₀ / deriv (fun t => N t + U t) t₀ ∧
      ∀ᶠ v : ℂ in 𝓝 (-1), N (ψ v) - U (ψ v) * v = 0 := by
  let f : ℂ → ℂ := fun t => N t / U t
  have hf : AnalyticAt ℂ f t₀ := hN.div hU hu
  have hN₀ : N t₀ = - U t₀ := by linear_combination hzero
  have hf₀ : f t₀ = -1 := by
    apply (div_eq_iff hu).2
    simpa using hN₀
  have hdf : deriv f t₀ = deriv (fun t => N t + U t) t₀ / U t₀ := by
    change deriv (N / U) t₀ = deriv (N + U) t₀ / U t₀
    rw [(hN.differentiableAt.hasDerivAt.div hU.differentiableAt.hasDerivAt hu).deriv,
      (hN.differentiableAt.hasDerivAt.add hU.differentiableAt.hasDerivAt).deriv, hN₀]
    field_simp [hu]
    ring
  have hd : deriv f t₀ ≠ 0 := by
    rw [hdf]
    exact div_ne_zero hD hu
  let ψ := HasStrictDerivAt.localInverse f (deriv f t₀) t₀ hf.hasStrictDerivAt hd
  have hψf : ψ (f t₀) = t₀ := (hf.hasStrictDerivAt.eventually_left_inverse hd).self_of_nhds
  have hψ₀ : ψ (-1) = t₀ := hf₀ ▸ hψf
  have hψ : AnalyticAt ℂ ψ (-1) := hf₀ ▸ hf.analyticAt_localInverse hd
  have hdψ : deriv ψ (-1) = (deriv f t₀)⁻¹ :=
    hf₀ ▸ (hf.hasStrictDerivAt.to_localInverse hd).hasDerivAt.deriv
  refine ⟨ψ, hψ₀, hψ, ?_, ?_⟩
  · rw [hdψ, hdf, inv_div]
  · have hr : ∀ᶠ v in 𝓝 (-1 : ℂ), f (ψ v) = v :=
      hf₀ ▸ hf.hasStrictDerivAt.eventually_right_inverse hd
    have hψt : Tendsto ψ (𝓝 (-1)) (𝓝 t₀) := hψ₀ ▸ hψ.continuousAt.tendsto
    have hUnear : ∀ᶠ v in 𝓝 (-1 : ℂ), U (ψ v) ≠ 0 :=
      hψt.eventually (hU.continuousAt.eventually_ne hu)
    filter_upwards [hr, hUnear] with v hval hnonzero
    have he := (div_eq_iff hnonzero).mp hval
    linear_combination he

end LinIsing.UISDC.SpectralDisplacement
