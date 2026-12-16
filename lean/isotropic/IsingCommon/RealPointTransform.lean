import IsingCommon.RealCurveEdges
import IsingCommon.RealCauchyRatio

/-! Rationalization of the cross-twist contractions, keeping all
half-angle endpoint factors. -/
namespace LinIsing.UISDC.RealSpin.Curve
noncomputable section
open External
variable {q : Phase} {x y : ℝ}

theorem mass_u (h : realPhase q x y) (θ : ℝ) :
    2*mass x y θ*U x y θ^2 = mass x y θ+H x y θ := by
  have a := mass_ne h θ
  rw [U_sq h]
  field_simp

theorem Vc (h : realPhase q x y) (θ : ℝ) :
    V x y θ*c θ = L x y (rad x y θ)*U x y θ*s θ := by
  apply mul_left_cancel₀ (show 2*mass x y θ*U x y θ ≠ 0 from
    mul_ne_zero (mul_ne_zero two_ne_zero (mass_ne h θ)) (U_pos h θ).ne')
  rw [V,←mul_assoc,mul_div_cancel₀ _ (mul_ne_zero
    (mul_ne_zero two_ne_zero (mass_ne h θ)) (U_pos h θ).ne'),←sc]
  have a := L_factor h θ
  rw [←mass_u h,←c_sq] at a
  linear_combination -s θ*a

theorem Vs (h : realPhase q x y) (θ : ℝ) :
    V x y θ*s θ = R x y (rad x y θ)*U x y θ*c θ := by
  apply mul_left_cancel₀ (show 2*mass x y θ*U x y θ ≠ 0 from
    mul_ne_zero (mul_ne_zero two_ne_zero (mass_ne h θ)) (U_pos h θ).ne')
  rw [V,←mul_assoc,mul_div_cancel₀ _ (mul_ne_zero
    (mul_ne_zero two_ne_zero (mass_ne h θ)) (U_pos h θ).ne'),←sc]
  have a := R_factor h θ
  rw [←mass_u h,←s_sq] at a
  linear_combination -c θ*a

theorem LR (h : realPhase q x y) (θ φ : ℝ) :
    (1+L x y (rad x y θ)*R x y (rad x y φ)) *
      (pole (top x y) (rad x y θ) * pole (bottom x y) (rad x y φ)) =
      gap x y * pole (rad x y θ) (rad x y φ) := by
  have a := top_pos h.1 y
  have b := bottom_pos h
  have c := pole_top h θ
  have d := pole_bottom h φ
  rw [L,R]
  field_simp
  unfold pole gap
  linear_combination -(rad x y θ-bottom x y)*(top x y-rad x y φ)*endpoint_mul h.1 y

theorem Ldiff (h : realPhase q x y) (θ φ : ℝ) :
    (L x y (rad x y θ)-L x y (rad x y φ)) *
      (pole (top x y) (rad x y θ)*pole (top x y) (rad x y φ)) =
      (-ell y / bottom x y)*gap x y*(rad x y θ-rad x y φ) := by
  have a := bottom_pos h
  have c := pole_top h θ
  have d := pole_top h φ
  rw [L,L]
  field_simp
  unfold pole gap
  ring

theorem Rdiff (h : realPhase q x y) (θ φ : ℝ) :
    (R x y (rad x y φ)-R x y (rad x y θ)) *
      (pole (bottom x y) (rad x y θ)*pole (bottom x y) (rad x y φ)) =
      (-ell y / top x y)*gap x y*(rad x y θ-rad x y φ) := by
  have a := top_pos h.1 y
  have c := pole_bottom h θ
  have d := pole_bottom h φ
  rw [R,R]
  field_simp
  unfold pole gap
  ring

theorem slope (h : realPhase q x y) (θ φ : ℝ) :
    Cauchy.slope (2*realB x y) (rad x y θ) (rad x y φ) (Real.cos θ) (Real.cos φ) := by
  have a := rad_pos h.1 y θ
  have b := rad_pos h.1 y φ
  have c := beta_pos h
  apply (eq_div_iff (show 2*realB x y*rad x y θ*rad x y φ ≠ 0 by positivity)).mpr
  rw [mul_comm]
  exact (rad_cross h θ φ).symm

theorem plus_minus (θ φ : ℝ) : plus θ φ * minus θ φ = (Real.cos θ - Real.cos φ)/2 := by
  rw [plus,minus,←sq_sub_sq,mul_pow,mul_pow]
  linear_combination c θ^2/2*s_sq φ + (1-Real.cos φ)/4*c_sq θ -
    s θ^2/2*c_sq φ - (1+Real.cos φ)/4*s_sq θ

theorem cos_opposite {n : ℕ} {θ φ : ℝ} (hp : phase θ ^ n = 1) (ha : phase φ ^ n = -1) :
    Real.cos θ ≠ Real.cos φ := by
  intro e
  have k : Real.sin θ ^ 2 = Real.sin φ ^ 2 := by
    have b := Real.sin_sq_add_cos_sq θ
    rw [e] at b
    linarith [Real.sin_sq_add_cos_sq φ]
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ k with a|a
  · have t : phase θ = phase φ := by simp only [phase,e,a]
    rw [t,ha] at hp
    norm_num at hp
  · have t : phase θ = star (phase φ) := by
      rw [phase_star,phase,e,a,Complex.ofReal_neg,mul_neg,sub_neg_eq_add]
    rw [t,←star_pow,ha,star_neg,star_one] at hp
    norm_num at hp

theorem rad_sep (h : realPhase q x y) {θ φ : ℝ}
    (e : Real.cos θ ≠ Real.cos φ) : rad x y θ ≠ rad x y φ := by
  intro a
  have t := slope h θ φ
  rw [Cauchy.slope,a,sub_self,zero_mul,zero_div] at t
  exact e (sub_eq_zero.mp t)

end
end LinIsing.UISDC.RealSpin.Curve
