import IsingCommon.UISDCSpectrumPrincipalRoot
import Mathlib.Analysis.Complex.RemovableSingularity

open Set Filter
open scoped Topology

namespace LinIsing.UISDC.SpectralLens

private noncomputable def sinhc (z : ℂ) : ℂ := dslope Complex.sinh 0 z

private theorem sinhc_zero : sinhc 0 = 1 := by
  simp [sinhc, Complex.deriv_sinh]

private theorem mul_sinhc (z : ℂ) : z * sinhc z = Complex.sinh z := by
  simpa [sinhc, smul_eq_mul] using sub_smul_dslope Complex.sinh (0 : ℂ) z

/-- Remove the common zero of the two axis couplings at infinite temperature. -/
theorem ratio_normalization {c d : ℝ} (hc : 0 < c) (hd : 0 < d) :
    ∃ G : ℂ → ℂ, EqOn G (fun t : ℂ => Complex.sinh ((d : ℂ) * t) /
        Complex.sinh ((c : ℂ) * t)) {0}ᶜ ∧ G 0 = ((d / c : ℝ) : ℂ) ∧
      AnalyticAt ℂ G 0 ∧ AnalyticAt ℂ (fun t => principalHalf (G t)) 0 ∧
      principalHalf (G 0) = (Real.sqrt (d / c) : ℂ) := by
  let G : ℂ → ℂ := fun t => (d : ℂ) * sinhc ((d : ℂ) * t) /
    ((c : ℂ) * sinhc ((c : ℂ) * t))
  have hc₀ : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  have hsinhc : Differentiable ℂ sinhc := by
    apply differentiableOn_univ.mp
    exact (Complex.differentiableOn_dslope (univ_mem (f := 𝓝 (0:ℂ)))).mpr Complex.differentiable_sinh.differentiableOn
  have H (e : ℂ) : AnalyticAt ℂ (fun t : ℂ => sinhc (e * t)) 0 :=
    (hsinhc.analyticAt _).comp (analyticAt_const.mul analyticAt_id)
  have hG : AnalyticAt ℂ G 0 :=
    (analyticAt_const.mul (H _)).div (analyticAt_const.mul (H _)) (by simpa [sinhc_zero] using hc₀)
  have h₀ : G 0 = ((d / c : ℝ) : ℂ) := by simp [G, sinhc_zero]
  refine ⟨G, ?_, h₀, hG, principalHalf_analytic hG (by rw [h₀]; exact div_pos hd hc), ?_⟩
  · intro t ht
    have ht₀ : t ≠ 0 := ht
    change G t = Complex.sinh ((d : ℂ)*t) / Complex.sinh ((c : ℂ)*t)
    rw [← mul_sinhc ((d : ℂ) * t), ← mul_sinhc ((c : ℂ) * t)]
    dsimp [G]
    by_cases hsc : sinhc ((c : ℂ) * t) = 0
    · simp [hsc]
    · field_simp [ht₀, hc₀, hsc]
  · rw [h₀]
    exact principalHalf_ofReal (div_pos hd hc)

end LinIsing.UISDC.SpectralLens
