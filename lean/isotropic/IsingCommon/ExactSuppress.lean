import IsingCommon.ExactTwoSides
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Numerical comparison in Appendix B: an exact enclosure of the optimal
width, and a rigorous attenuation bound at each of the three listed widths.
This is for a unit exponential, not a convergence claim about extrapolation. -/

namespace LinIsing.ISO.Sharp.Five
noncomputable section
open Complex Filter Set MeasureTheory Metric Asymptotics
open BoundaryJets.Appendix BoundaryJets.RadialContinuation
open IsingBulk.AnisoF002.NegativeHT.Angular
open LinIsing.UISDC.Radial.Chart
open scoped BigOperators Topology Real ComplexConjugate
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

def offset := sStar.arg+π/2

theorem s_tanh (t : ℝ) : toS (Real.tanh t)=(Real.sinh (2*t):ℂ) := by
  rw [toS,Real.sinh_two_mul,Real.tanh_eq_sinh_div_cosh]
  have h : ((Real.cosh t:ℝ):ℂ)≠0 := ofReal_ne_zero.mpr (Real.cosh_pos t).ne'
  have e : (Real.cosh t:ℂ)^2-(Real.sinh t:ℂ)^2=1 := by
    exact_mod_cast Real.cosh_sq_sub_sinh_sq t
  simp only [Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_ofNat]
  rw [show (1:ℂ)-((Real.sinh t:ℂ)/(Real.cosh t:ℂ))^2=1/(Real.cosh t:ℂ)^2 by
    field_simp; exact e]
  field_simp

theorem offset_sin : Real.sin offset= -1/4 := by
  rw [offset,Real.sin_add_pi_div_two,Complex.cos_arg star_ne,star_norm,star_re,div_one]

theorem offset_bounds : -0.253<offset ∧ offset≤ -0.25 := by
  have h : sStar.arg<0 := Complex.arg_neg_iff.mpr (by rw [star_im];linarith [S15.1])
  have h₁ : offset<π/2 := by unfold offset;linarith
  have h₂ : -(π/2)<offset := by unfold offset;linarith [neg_pi_lt_arg sStar]
  have hn : offset<0 := by
    by_contra! hk
    have e := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) h₁.le hk
    rw [Real.sin_zero,offset_sin] at e
    norm_num at e
  refine ⟨?_,by linarith [offset_sin,Real.le_sin hn.le]⟩
  by_contra! hk
  have h₃ := Real.sin_le_sin_of_le_of_le_pi_div_two
    (show -(π/2)≤0.253 by linarith [Real.pi_pos]) (show -offset≤π/2 by linarith)
    (show (0.253:ℝ)≤ -offset by linarith)
  rw [Real.sin_neg,offset_sin] at h₃
  linarith [Real.sin_gt_sub_cube (by norm_num : (0:ℝ)<0.253)]

theorem optimal_width : |2*π/|offset|-25|<1/2 := by
  have h:=offset_bounds
  rw [abs_lt,abs_of_neg (show offset<0 by linarith [h.2])]
  have hp : 0< -offset := by linarith [h.2]
  constructor
  · rw [lt_sub_iff_add_lt,lt_div_iff₀ hp]
    linarith [h.1,Real.pi_gt_d2]
  · rw [sub_lt_iff_lt_add,div_lt_iff₀ hp]
    linarith [h.2,Real.pi_lt_d2]

theorem offset_half : (1:ℝ)/8 ≤ |Real.sin (offset/2)| := by
  have h := Real.sin_two_mul (offset/2)
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ)≠0),offset_sin] at h
  have u:=congrArg (fun x:ℝ=>|x|) h
  rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at u
  norm_num at u
  linarith [mul_le_mul_of_nonneg_left (Real.abs_cos_le_one (offset/2))
    (show 0≤2*|Real.sin (offset/2)| by positivity)]

theorem attenuation (h : ℕ) (hw : h=11 ∨ h=12 ∨ h=13) :
    |multiplier h offset| < 1/10 := by
  have h₁:=offset_bounds.1
  have h₂:=offset_bounds.2
  have he := Real.abs_sin_sub_sin_le (((2*h+1:ℕ):ℝ)*offset/2) (-π)
  rw [Real.sin_neg,Real.sin_pi,neg_zero,sub_zero] at he
  have hu := offset_half
  have hu' : 0 < |Real.sin (offset/2)| := by linarith
  rw [multiplier,abs_div,abs_mul,abs_of_pos (by positivity : 0<((2*h+1:ℕ):ℝ)),
    div_lt_iff₀ (by positivity)]
  refine he.trans_lt ?_
  rw [abs_lt]
  rcases hw with rfl|rfl|rfl <;> norm_num <;> constructor <;>
    linarith [Real.pi_gt_d2,Real.pi_lt_d2]

theorem attenuation_42 (h : ℕ) (hw : h=11 ∨ h=12 ∨ h=13) (x : ℝ) :
    ‖(avg h)^[42] (osc offset) x‖ < (1/10:ℝ)^42 := by
  have hn : Real.sin (offset/2)≠0 := abs_pos.mp (by linarith [offset_half])
  rw [repeated_response h 42 offset hn,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,
    osc,norm_exp_ofReal_mul_I,mul_one]
  exact pow_lt_pow_left₀ (attenuation h hw) (abs_nonneg _) (by decide)

end
end LinIsing.ISO.Sharp.Five

