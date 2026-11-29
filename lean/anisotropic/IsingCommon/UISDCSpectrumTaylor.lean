import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import Mathlib.Tactic

/-! Quantitative Taylor lemmas used for the original fourth-order slice
geometry remainders. -/

namespace LinIsing.UISDC.SliceSpectrum
noncomputable section
open Filter Asymptotics
open scoped Topology

theorem analytic_linear_remainder {𝕜 : Type*} [RCLike 𝕜]
    {f : 𝕜 → 𝕜} {a : 𝕜} (hf : AnalyticAt 𝕜 f a) :
    (fun u => f (a + u) - f a - deriv f a * u) =O[𝓝 0] (fun u => u ^ 2) := by
  obtain ⟨p, hp⟩ := hf
  have h1 (u : 𝕜) : p 1 (fun _ => u) = u * p 1 (fun _ => 1) := by
    simp
  have hpartial (u : 𝕜) : p.partialSum 2 u = f a + deriv f a * u := by
    simp only [FormalMultilinearSeries.partialSum, Finset.sum_range_succ,
      Finset.sum_range_zero, zero_add, hp.coeff_zero]
    rw [h1, ← hp.deriv]
    ring
  rw [← isBigO_norm_right]
  simpa only [hpartial, sub_add_eq_sub_sub, norm_pow] using
    hp.isBigO_sub_partialSum_pow 2

theorem cosine_scaled_quartic_remainder (c : ℝ) :
    (fun y : ℝ => Real.cos (c * y) - 1 + c ^ 2 / 2 * y ^ 2)
      =O[𝓝 0] (fun y => y ^ 4) := by
  refine isBigO_iff.mpr ⟨(5 / 96 : ℝ) * |c| ^ 4, ?_⟩
  have hsmall : ∀ᶠ y : ℝ in 𝓝 0, |c * y| < 1 := by
    exact (show ContinuousAt (fun y : ℝ => |c * y|) 0 by fun_prop).eventually_lt_const
      (by norm_num)
  filter_upwards [hsmall] with y hy
  simp only [Real.norm_eq_abs, abs_pow]
  calc
    |Real.cos (c * y) - 1 + c ^ 2 / 2 * y ^ 2| =
        |Real.cos (c * y) - (1 - (c * y) ^ 2 / 2)| := by congr 1; ring
    _ ≤ |c * y| ^ 4 * (5 / 96) := Real.cos_bound hy.le
    _ = (5 / 96 : ℝ) * |c| ^ 4 * |y| ^ 4 := by rw [abs_mul, mul_pow]; ring

theorem cosine_scaled_sub_one_quadratic (c : ℝ) :
    (fun y : ℝ => Real.cos (c * y) - 1) =O[𝓝 0] (fun y => y ^ 2) := by
  have hcos : (fun y : ℝ => Real.cos y - 1) =O[𝓝 0] (fun y => y ^ 2) := by
    simpa using analytic_linear_remainder (a := (0 : ℝ)) Real.analyticAt_cos
  have hlim : Tendsto (fun y : ℝ => c * y) (𝓝 0) (𝓝 0) := by
    simpa using (show ContinuousAt (fun y : ℝ => c * y) 0 by fun_prop).tendsto
  have hlin : (fun y : ℝ => c * y) =O[𝓝 0] (fun y => y) :=
    (isBigO_refl (fun y : ℝ => y) (𝓝 0)).const_mul_left c
  exact (hcos.comp_tendsto hlim).trans (hlin.pow 2)

/-- Composing an analytic inverse profile with `cos(c y)` retains the
fourth-order remainder, rather than only an `o(y²)` error. -/
theorem analytic_comp_cosine_quartic {f : ℝ → ℝ} (hf : AnalyticAt ℝ f 1) (c : ℝ) :
    (fun y : ℝ => f (Real.cos (c * y)) - f 1 + deriv f 1 * c ^ 2 / 2 * y ^ 2)
      =O[𝓝 0] (fun y => y ^ 4) := by
  have hlim : Tendsto (fun y : ℝ => Real.cos (c * y) - 1) (𝓝 0) (𝓝 0) := by
    simpa using (show ContinuousAt (fun y : ℝ => Real.cos (c * y) - 1) 0 by fun_prop).tendsto
  have hrem := (analytic_linear_remainder hf).comp_tendsto hlim
  have hcomp := hrem.trans ((cosine_scaled_sub_one_quadratic c).pow 2)
  have hcomp4 : (fun y : ℝ => f (1 + (Real.cos (c * y) - 1)) - f 1 -
      deriv f 1 * (Real.cos (c * y) - 1)) =O[𝓝 0] (fun y => y ^ 4) := by
    simpa only [Function.comp_def, ← pow_mul] using hcomp
  apply (hcomp4.add ((cosine_scaled_quartic_remainder c).const_mul_left (deriv f 1))).congr_left
  intro y
  rw [show 1 + (Real.cos (c * y) - 1) = Real.cos (c * y) by ring]
  ring

/-- The complex local inverse at the negative endpoint has the same fourth
order error when the transverse coordinate is the adjacent cosine value. -/
theorem analytic_comp_neg_cosine_quartic {f : ℂ → ℂ}
    (hf : AnalyticAt ℂ f (-1)) (c : ℝ) :
    (fun y : ℝ => f (-(Real.cos (c * y) : ℂ)) - f (-1) -
      deriv f (-1) * (c : ℂ) ^ 2 / 2 * (y : ℂ) ^ 2)
      =O[𝓝 0] (fun y => y ^ 4) := by
  have hlim : Tendsto (fun y : ℝ => ((1 - Real.cos (c * y) : ℝ) : ℂ))
      (𝓝 0) (𝓝 0) := by
    simpa using (show ContinuousAt
      (fun y : ℝ => ((1 - Real.cos (c * y) : ℝ) : ℂ)) 0 by fun_prop).tendsto
  have hdelta : (fun y : ℝ => ((1 - Real.cos (c * y) : ℝ) : ℂ))
      =O[𝓝 0] (fun y => y ^ 2) := by
    have hcast : (fun y : ℝ => ((1 - Real.cos (c * y) : ℝ) : ℂ))
        =O[𝓝 0] (fun y : ℝ => 1 - Real.cos (c * y)) :=
      isBigO_of_le (𝓝 0) (fun y => by simp only [Complex.norm_real, le_refl])
    exact hcast.trans ((cosine_scaled_sub_one_quadratic c).neg_left.congr_left
      (fun y => by ring))
  have hcomp := ((analytic_linear_remainder hf).comp_tendsto hlim).trans (hdelta.pow 2)
  have hcomp4 : (fun y : ℝ => f (-1 + ((1 - Real.cos (c * y) : ℝ) : ℂ)) -
      f (-1) - deriv f (-1) * ((1 - Real.cos (c * y) : ℝ) : ℂ))
      =O[𝓝 0] (fun y => y ^ 4) := by
    simpa only [Function.comp_def, ← pow_mul] using hcomp
  have hcos : (fun y : ℝ => ((Real.cos (c * y) - 1 + c ^ 2 / 2 * y ^ 2 : ℝ) : ℂ))
      =O[𝓝 0] (fun y => y ^ 4) := by
    exact (isBigO_of_le (𝓝 0)
      (fun y : ℝ => show ‖((Real.cos (c * y) - 1 + c ^ 2 / 2 * y ^ 2 : ℝ) : ℂ)‖ ≤
        ‖Real.cos (c * y) - 1 + c ^ 2 / 2 * y ^ 2‖ by
          simp only [Complex.norm_real, le_refl])).trans (cosine_scaled_quartic_remainder c)
  apply (hcomp4.sub (hcos.const_mul_left (deriv f (-1)))).congr_left
  intro y
  push_cast
  rw [show (-1 : ℂ) + (1 - Complex.cos ((c : ℂ) * (y : ℂ))) =
    -Complex.cos ((c : ℂ) * (y : ℂ)) by ring]
  ring

end
end LinIsing.UISDC.SliceSpectrum
