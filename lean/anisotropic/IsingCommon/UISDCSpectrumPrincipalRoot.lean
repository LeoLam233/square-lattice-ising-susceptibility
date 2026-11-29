import IsingCommon.UISDCSpectrumLensCore
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

open Filter
open scoped Topology

namespace LinIsing.UISDC.SpectralLens

/-- The single branch of the square root on the right half-plane. -/
noncomputable def principalHalf (z : ℂ) : ℂ := z ^ (1 / 2 : ℂ)

theorem principalHalf_sq (z : ℂ) : principalHalf z ^ 2 = z := by
  change (z ^ (1 / 2 : ℂ)) ^ 2 = z
  rw [one_div]
  exact Complex.cpow_nat_inv_pow z (n := 2) (by decide)

theorem principalHalf_pos {z : ℂ} (hz : 0 < z.re) : 0 < (principalHalf z).re := by
  have h₀ : z ≠ 0 := by
    rintro rfl
    simp at hz
  have harg := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz))
  have hargHalf : (Complex.log z * (1 / 2 : ℂ)).im = z.arg / 2 := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.im_mul_ofReal,
      Complex.log_im]
    ring
  rw [principalHalf, Complex.cpow_def_of_ne_zero h₀, Complex.exp_re, hargHalf]
  exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo
    ⟨by linarith [harg.1, Real.pi_pos], by linarith [harg.2, Real.pi_pos]⟩)

theorem principalHalf_analytic {f : ℂ → ℂ} {x : ℂ} (hf : AnalyticAt ℂ f x) (hx : 0 < (f x).re) :
    AnalyticAt ℂ (fun t => principalHalf (f t)) x := by
  have hslit : f x ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl hx)
  have h : DifferentiableOn ℂ principalHalf Complex.slitPlane := by
    intro w hw
    exact (Complex.hasStrictDerivAt_cpow_const (c := (1 / 2 : ℂ)) hw).hasDerivAt.differentiableAt.differentiableWithinAt
  exact (h.analyticAt (Complex.isOpen_slitPlane.mem_nhds hslit)).comp hf

theorem principalHalf_ofReal {x : ℝ} (hx : 0 < x) :
    principalHalf (x : ℂ) = (Real.sqrt x : ℂ) := by
  have hsq : (Real.sqrt x : ℂ) ^ 2 = (x : ℂ) := by
    exact_mod_cast Real.sq_sqrt hx.le
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp ((principalHalf_sq (x : ℂ)).trans hsq.symm) with h | h
  · exact h
  · have hp := principalHalf_pos (z := (x : ℂ)) (by simpa using hx)
    rw [h, Complex.neg_re, Complex.ofReal_re] at hp
    linarith [Real.sqrt_nonneg x]

end LinIsing.UISDC.SpectralLens
