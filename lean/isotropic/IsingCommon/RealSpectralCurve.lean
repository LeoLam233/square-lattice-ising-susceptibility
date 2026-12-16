import IsingCommon.RealOnShell
import IsingCommon.RealCouplings
import IsingCommon.ManuscriptPeriodicModel

/-! The physical dispersion and its signed continuation at quasimomentum
zero. No sign choice is made by continuity or by a presumed spin formula. -/
namespace LinIsing.UISDC.RealSpin.Curve
noncomputable section
open External Spin
open scoped BigOperators

def A (x : ℝ) := Real.cosh (2*x) / Real.sinh (2*x)
def B (x : ℝ) := 1 / Real.sinh (2*x)
def C (y : ℝ) := Real.cosh (2*y)
def D (y : ℝ) := Real.sinh (2*y)
def H (x y θ : ℝ) := A x * D y - B x * C y * Real.cos θ
def G (x y : ℝ) := A x * C y
def phase (θ : ℝ) : ℂ := (Real.cos θ:ℂ) - Complex.I * Real.sin θ
def E (θ : ℝ) : ℂ := (Real.cos (θ/2):ℂ) + Complex.I * Real.sin (θ/2)
def top (x y : ℝ) := (A x + B x) * (C y - D y)
def bottom (x y : ℝ) := (A x - B x) * (C y - D y)
def trueR (x y θ : ℝ) := Real.exp (-gamma x y θ)
def trueH (x y θ : ℝ) := Real.sinh (gamma x y θ)
def rad (x y θ : ℝ) := if Real.cos θ = 1 then top x y else trueR x y θ
def mass (x y θ : ℝ) := if Real.cos θ = 1 then H x y θ else trueH x y θ

variable {q : Phase} {x y : ℝ}

theorem A_pos (hx : 0 < x) : 0 < A x := div_pos (Real.cosh_pos _)
  (Real.sinh_pos_iff.mpr (by positivity))
theorem B_pos (hx : 0 < x) : 0 < B x := one_div_pos.mpr (Real.sinh_pos_iff.mpr (by positivity))
theorem C_pos (y : ℝ) : 0 < C y := Real.cosh_pos _
theorem D_pos (hy : 0 < y) : 0 < D y := Real.sinh_pos_iff.mpr (by positivity)
theorem AB (hx : 0 < x) : A x ^ 2 - B x ^ 2 = 1 := by
  have h : Real.sinh (2*x) ≠ 0 := (Real.sinh_pos_iff.mpr (by positivity)).ne'
  rw [A,B,div_pow,div_pow,←sub_div,one_pow,Real.cosh_sq,add_sub_cancel_right,div_self (pow_ne_zero 2 h)]
theorem CD (y : ℝ) : C y ^ 2 - D y ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq _

theorem difference (y : ℝ) : C y - D y = Real.exp (-(2*y)) := by
  rw [C,D,Real.cosh_eq,Real.sinh_eq]
  ring

theorem top_pos (hx : 0 < x) (y : ℝ) : 0 < top x y :=
  mul_pos (add_pos (A_pos hx) (B_pos hx)) (by rw [difference]; exact Real.exp_pos _)

theorem top_inv (hx : 0 < x) (y : ℝ) : (top x y)⁻¹ = (A x - B x) * (C y + D y) := by
  apply inv_eq_of_mul_eq_one_right
  rw [top,mul_mul_mul_comm,←sq_sub_sq,mul_comm (C y-D y),←sq_sub_sq,AB hx,CD,one_mul]

theorem W_eq (x y θ : ℝ) : realW x y θ = A x * C y - B x * D y * Real.cos θ := by
  unfold realW A B C D
  ring

theorem beta_eq (x y : ℝ) : realB x y = B x * D y := by
  unfold realB B D
  ring

theorem trueR_pos (x y θ : ℝ) : 0 < trueR x y θ := Real.exp_pos _
theorem trueR_lt (h : realPhase q x y) (θ : ℝ) : trueR x y θ < 1 :=
  Real.exp_lt_one_iff.mpr (neg_neg_of_pos (gamma_pos q h θ))
theorem trueH_pos (h : realPhase q x y) (θ : ℝ) : 0 < trueH x y θ :=
  Real.sinh_pos_iff.mpr (gamma_pos q h _)

theorem rad_pos (hx : 0 < x) (y θ : ℝ) : 0 < rad x y θ := by
  unfold rad
  split
  · exact top_pos hx _
  · exact trueR_pos _ _ _

theorem trueW (h : realPhase q x y) (θ : ℝ) :
    ( (trueR x y θ)⁻¹+trueR x y θ ) / 2 = realW x y θ := by
  rw [trueR,Real.exp_neg,inv_inv,←Real.exp_neg,←Real.cosh_eq]
  exact Real.cosh_arcosh (realW_gt_one q h _).le

theorem trueMass (x y θ : ℝ) :
    ((trueR x y θ)⁻¹-trueR x y θ)/2 = trueH x y θ := by
  rw [trueR,trueH,Real.sinh_eq,Real.exp_neg,inv_inv]

theorem radial_W (h : realPhase q x y) (θ : ℝ) :
    ((rad x y θ)⁻¹+rad x y θ)/2 = realW x y θ := by
  unfold rad
  split
  next e => rw [top_inv h.1,top,W_eq,e]; ring
  next => exact trueW h _

theorem radial_H (hx : 0 < x) (y θ : ℝ) :
    ((rad x y θ)⁻¹-rad x y θ)/2 = mass x y θ := by
  unfold rad mass
  split
  next e => rw [top_inv hx,top,H,e]; ring
  next => exact trueMass _ _ _

theorem mass_sq (h : realPhase q x y) (θ : ℝ) :
    mass x y θ ^ 2 = realW x y θ ^ 2-1 := by
  rw [←radial_H h.1,←radial_W h]
  have e := (rad_pos h.1 y θ).ne'
  field_simp
  ring

theorem leg_sq (hx : 0 < x) (y θ : ℝ) :
    H x y θ ^ 2 + (B x * Real.sin θ)^2 = realW x y θ ^ 2 - 1 := by
  rw [H,W_eq]
  linear_combination -(A x^2-B x^2 * Real.cos θ^2) * CD y - AB hx +
    B x^2 * Real.sin_sq_add_cos_sq θ

theorem mass_ne (h : realPhase q x y) (θ : ℝ) : mass x y θ ≠ 0 := by
  have a := realW_gt_one q h θ
  intro e
  have b := mass_sq h θ
  rw [e] at b
  nlinarith

theorem mass_formula (h : realPhase q x y) (θ : ℝ) :
    H x y θ ^ 2 + (B x * Real.sin θ)^2 = mass x y θ ^ 2 :=
  (leg_sq h.1 _ _).trans (mass_sq h _).symm

theorem ratio_gt (h : realPhase q x y) (θ : ℝ) : -1 < H x y θ / mass x y θ := by
  by_cases e : Real.cos θ = 1
  · have hr : H x y θ = mass x y θ := by simp [mass,e]
    rw [hr,div_self (mass_ne h θ)]
    norm_num
  have hm : 0 < mass x y θ := by simpa [mass,e] using trueH_pos h θ
  rw [lt_div_iff₀ hm,neg_one_mul]
  by_cases k : Real.sin θ = 0
  · have hc : Real.cos θ = -1 := by
      have t := Real.sin_sq_add_cos_sq θ
      rw [k] at t
      rcases eq_or_eq_neg_of_sq_eq_sq _ _ (show Real.cos θ ^ 2 = 1^2 by nlinarith) with a|a
      · exact (e a).elim
      · exact a
    rw [H,hc,mul_neg_one,sub_neg_eq_add]
    exact lt_trans (neg_neg_of_pos hm)
      (add_pos (mul_pos (A_pos h.1) (D_pos h.2.1)) (mul_pos (B_pos h.1) (C_pos _)))
  have hs := sq_pos_of_ne_zero (mul_ne_zero (B_pos h.1).ne' k)
  nlinarith [mass_formula h θ]

end
end LinIsing.UISDC.RealSpin.Curve
