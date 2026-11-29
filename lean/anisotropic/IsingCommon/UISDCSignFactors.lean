import IsingCommon.UISDCSpectralSymmetries

/-! The squared endpoint factors can be compared without choosing any
branches. Their real profiles use absolute values of both real coordinates. -/
noncomputable section
namespace LinIsing.UISDC.WholeSpectrum
open Set Real

def factor (x u y : ℝ) : ℝ := cosh u^2*cos y^2-cosh x^2*sinh u^2
def threshold (x u : ℝ) : ℝ := cosh x*tanh |u|

theorem threshold_nonneg (x u : ℝ) : 0≤threshold x u := by
  have h := Profiles.tanh_strictMono.monotone (abs_nonneg u)
  rw [tanh_zero] at h
  exact mul_nonneg (cosh_pos x).le h

theorem factor_eq (x u y : ℝ) : factor x u y=cosh u^2*(|cos y|^2-(threshold x u)^2) := by
  rw [factor,threshold,tanh_eq_sinh_div_cosh,cosh_abs,←abs_sinh,sq_abs]
  field_simp [ne_of_gt (cosh_pos u)]
  rw [sq_abs]

theorem factor_pos (x u y : ℝ) : 0<factor x u y ↔ threshold x u < |cos y| := by
  rw [factor_eq,mul_pos_iff_of_pos_left (sq_pos_of_pos (cosh_pos u)),sub_pos,sq_lt_sq,
    abs_of_nonneg (threshold_nonneg _ _),abs_abs]

theorem factor_neg (x u y : ℝ) : factor x u y<0 ↔ |cos y|<threshold x u := by
  rw [factor_eq,show 0=cosh u^2*0 by ring,mul_lt_mul_iff_right₀ (sq_pos_of_pos (cosh_pos u)),sub_neg,sq_lt_sq,
    abs_of_nonneg (threshold_nonneg _ _),abs_abs]

theorem factor_eq_zero (x u y : ℝ) : factor x u y=0 ↔ |cos y|=threshold x u := by
  constructor
  · intro h
    apply le_antisymm
    · exact le_of_not_gt (fun e => ((factor_pos _ _ _).mpr e).ne' h)
    · exact le_of_not_gt (fun e => ((factor_neg _ _ _).mpr e).ne h)
  · intro h
    rw [factor_eq,h,sub_self,mul_zero]

theorem residual_cos (y : ℝ) : cos (y-nearestPeak y)=|cos y| := by
  have hd := abs_le.mp (peak_distance y)
  have hp := cos_nonneg_of_mem_Icc (show y-nearestPeak y∈Icc (-(π/2)) (π/2) from hd)
  have he := peak_cos_sq (y-nearestPeak y) y
  rw [sub_add_cancel] at he
  have ee := ((sq_eq_sq_iff_abs_eq_abs _ _).mp he).symm
  simpa only [abs_of_nonneg hp] using ee

theorem residual_interior {y : ℝ} (hn : cos y≠0) : |y-nearestPeak y|<π/2 := by
  apply lt_of_le_of_ne (peak_distance y)
  intro h
  have hc : cos |y-nearestPeak y|=cos (y-nearestPeak y) := by
    rcases abs_choice (y-nearestPeak y) with he|he
    · rw [he]
    · rw [he,cos_neg]
  have hz : cos (y-nearestPeak y)=0 := by rw [←hc,h,cos_pi_div_two]
  exact hn (abs_eq_zero.mp ((residual_cos y).symm.trans hz))

end LinIsing.UISDC.WholeSpectrum
