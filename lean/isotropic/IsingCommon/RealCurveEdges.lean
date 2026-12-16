import IsingCommon.RealMixedAngles

/-! Endpoint coordinates and the two rational half-angle ratios. No
division by a half-angle sine/cosine, including at 0 and π. -/
namespace LinIsing.UISDC.RealSpin.Curve
noncomputable section
open External
open scoped Real
variable {q : Phase} {x y : ℝ}

def ell (y : ℝ) := C y - D y
def gap (x y : ℝ) := 1 - top x y * bottom x y
def pole (t r : ℝ) := 1-t*r
def L (x y r : ℝ) := -ell y / bottom x y * ((r-bottom x y)/pole (top x y) r)
def R (x y r : ℝ) := -ell y / top x y * ((top x y-r)/pole (bottom x y) r)

theorem ell_pos (y : ℝ) : 0 < ell y := by rw [ell,difference]; exact Real.exp_pos _

theorem endpoint_mul (hx : 0 < x) (y : ℝ) : top x y * bottom x y = ell y ^ 2 := by
  rw [top,bottom,mul_mul_mul_comm,←sq_sub_sq,AB hx,one_mul,ell,_root_.sq]

theorem gap_eq (hx : 0 < x) (y : ℝ) : gap x y = 2 * D y * ell y := by
  rw [gap,endpoint_mul hx,ell]
  linear_combination - CD y

theorem gap_pos (h : realPhase q x y) : 0 < gap x y := by
  rw [gap_eq h.1]
  exact mul_pos (mul_pos two_pos (D_pos h.2.1)) (ell_pos _)

theorem rad_zero (x y : ℝ) : rad x y 0 = top x y := by simp [rad]

theorem rad_pi (h : realPhase q x y) : rad x y π = bottom x y := by
  have hm : mass x y π = H x y π := by
    have a := leg_sq h.1 y π
    rw [Real.sin_pi,mul_zero,zero_pow (by decide),add_zero,←mass_sq h] at a
    have b : 0 < H x y π := by
      rw [H,Real.cos_pi,mul_neg_one,sub_neg_eq_add]
      exact add_pos (mul_pos (A_pos h.1) (D_pos h.2.1)) (mul_pos (B_pos h.1) (C_pos _))
    have k : 0 < mass x y π := by simpa [mass,show (-1:ℝ)≠1 by norm_num] using trueH_pos h π
    nlinarith
  rw [←radial_H h.1] at hm
  have a := radial_W h π
  rw [W_eq,Real.cos_pi] at a
  rw [H,Real.cos_pi] at hm
  rw [bottom]
  linear_combination a - hm

theorem bottom_pos (h : realPhase q x y) : 0 < bottom x y := by
  rw [←rad_pi h]
  exact rad_pos h.1 _ _

theorem pole_top (h : realPhase q x y) (θ : ℝ) : pole (top x y) (rad x y θ) ≠ 0 := by
  rw [pole,←rad_zero]
  exact no_pole h _ _

theorem pole_bottom (h : realPhase q x y) (θ : ℝ) : pole (bottom x y) (rad x y θ) ≠ 0 := by
  rw [pole,←rad_pi h]
  exact no_pole h _ _

theorem s_sq (θ : ℝ) : 2 * s θ ^ 2 = 1 - Real.cos θ := by
  rw [s]
  linarith [half_cos θ,Real.sin_sq_add_cos_sq (θ/2)]
theorem c_sq (θ : ℝ) : 2 * c θ ^ 2 = 1 + Real.cos θ := by
  rw [c]
  linarith [half_cos θ,Real.sin_sq_add_cos_sq (θ/2)]
theorem sc (θ : ℝ) : 2*s θ*c θ = Real.sin θ := by
  unfold s c
  rw [←Real.sin_two_mul,mul_div_cancel₀ _ two_ne_zero]

theorem gap_mass (h : realPhase q x y) (θ : ℝ) :
    (mass x y θ + H x y θ) * (rad x y θ * gap x y) =
       pole (top x y) (rad x y θ) * pole (bottom x y) (rad x y θ) := by
  have f : D y * H x y θ = C y * realW x y θ - A x := by
    rw [H,W_eq]
    linear_combination -A x * CD y
  have r := (rad_pos h.1 y θ).ne'
  rw [←radial_W h] at f
  rw [←radial_H h.1,gap_eq h.1]
  calc
    _ = ell y * ((D y+C y) + (C y-D y) * (rad x y θ)^2 - 2*A x*rad x y θ) := by
      field_simp at f ⊢
      linear_combination ell y * f
    _ = _ := by
      rw [pole,pole]
      have u : top x y + bottom x y = 2*A x*ell y := by rw [top,bottom,ell];ring
      have v : ell y*(D y+C y) = 1 := by rw [ell,mul_comm,add_comm,←sq_sub_sq,CD]
      rw [show C y-D y = ell y from rfl]
      linear_combination v - (rad x y θ)^2 * endpoint_mul h.1 y + rad x y θ * u

theorem u_factor (h : realPhase q x y) (θ : ℝ) :
    U x y θ ^ 2 * (gap x y * (1 - rad x y θ ^ 2)) =
      pole (top x y) (rad x y θ) * pole (bottom x y) (rad x y θ) := by
  have a : 1-rad x y θ^2 = 2*mass x y θ*rad x y θ := by
    rw [←radial_H h.1]
    have r := (rad_pos h.1 y θ).ne'
    field_simp
  rw [a,U_sq h,←gap_mass h]
  have m := mass_ne h θ
  field_simp

theorem L_factor (h : realPhase q x y) (θ : ℝ) :
    L x y (rad x y θ) * (mass x y θ + H x y θ) = -B x * (1+Real.cos θ) := by
  have g := gap_mass h θ
  have a := rad_cross h θ π
  rw [rad_pi h,Real.cos_pi,sub_neg_eq_add,add_comm (Real.cos θ),beta_eq] at a
  rw [gap_eq h.1] at g
  have r := rad_pos h.1 y θ
  have b := bottom_pos h
  have p := pole_top h θ
  have d := D_pos h.2.1
  rw [L]
  field_simp
  apply mul_left_cancel₀ (show 2*D y*rad x y θ ≠ 0 by positivity)
  unfold pole at *
  linear_combination -(rad x y θ-bottom x y)*g - (1-top x y*rad x y θ)*a

theorem R_factor (h : realPhase q x y) (θ : ℝ) :
    R x y (rad x y θ) * (mass x y θ + H x y θ) = -B x * (1-Real.cos θ) := by
  have g := gap_mass h θ
  have a := rad_cross h 0 θ
  rw [rad_zero,Real.cos_zero,beta_eq] at a
  rw [gap_eq h.1] at g
  have r := rad_pos h.1 y θ
  have b := top_pos h.1 y
  have p := pole_bottom h θ
  have d := D_pos h.2.1
  rw [R]
  field_simp
  apply mul_left_cancel₀ (show 2*D y*rad x y θ ≠ 0 by positivity)
  unfold pole at *
  linear_combination -(top x y-rad x y θ)*g - (1-bottom x y*rad x y θ)*a

end
end LinIsing.UISDC.RealSpin.Curve
