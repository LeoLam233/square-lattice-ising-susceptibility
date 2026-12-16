import IsingCommon.RealPointTransform

/-! Factored Cauchy form of both scalar blocks, including periodic singletons. -/
namespace LinIsing.UISDC.RealSpin.Curve
noncomputable section
open External Spin
variable {q : Phase} {x y : ℝ}

def f (x y θ : ℝ) := rad x y θ * U x y θ / pole (top x y) (rad x y θ)
def g (x y θ : ℝ) := rad x y θ * U x y θ / pole (bottom x y) (rad x y θ)
def F (x y θ : ℝ) := s θ*f x y θ
def J (x y θ : ℝ) := c θ*g x y θ

def kappa (n : ℕ) (x y : ℝ) := 4 * realB x y * gap x y / n
def dReal (n : ℕ) (x y θ φ : ℝ) :=
  kappa n x y * (F x y θ * J x y φ + J x y θ * F x y φ) / (rad x y θ - rad x y φ)
def cReal (n : ℕ) (x y θ φ : ℝ) :=
  -kappa n x y * (ell y / bottom x y * (F x y θ * F x y φ) +
    ell y / top x y * (J x y θ * J x y φ)) / pole (rad x y θ) (rad x y φ)
def refReal (n : ℕ) (θ φ : ℝ) := 2 / (n:ℝ) * plus θ φ / (Real.cos θ - Real.cos φ)

theorem dterm (h : realPhase q x y) {θ φ : ℝ} (e : Real.cos θ ≠ Real.cos φ) :
    2*realB x y * gap x y * F x y θ * J x y φ / (rad x y θ-rad x y φ) *
      (Real.cos θ-Real.cos φ) =
     U x y θ * U x y φ * (s θ*c φ) * (1+L x y (rad x y θ)*R x y (rad x y φ)) := by
  have r := rad_pos h.1 y θ
  have t := rad_pos h.1 y φ
  have b := beta_pos h
  have p := pole_top h θ
  have l := pole_bottom h φ
  have u := sub_ne_zero.mpr (rad_sep h e)
  have z := slope h θ φ
  rw [Cauchy.slope] at z
  rw [z,F,J,f,g]
  field_simp
  change gap x y * s θ * U x y θ * c φ * U x y φ * pole (rad x y θ) (rad x y φ) = _
  linear_combination -s θ * U x y θ * c φ * U x y φ * LR h θ φ

theorem ctermF (h : realPhase q x y) (θ φ : ℝ) :
    -2*realB x y * gap x y * (ell y / bottom x y) * F x y θ * F x y φ /
      pole (rad x y θ) (rad x y φ) * (Real.cos θ-Real.cos φ) =
     U x y θ * U x y φ * (s θ*s φ) * (L x y (rad x y θ)-L x y (rad x y φ)) := by
  have r := rad_pos h.1 y θ
  have t := rad_pos h.1 y φ
  have b := beta_pos h
  have p := pole_top h θ
  have l := pole_top h φ
  have u := no_pole h θ φ
  have z := slope h θ φ
  rw [Cauchy.slope] at z
  have bn := bottom_pos h
  rw [z,F,F,f,f,show pole (rad x y θ) (rad x y φ) = 1-rad x y θ*rad x y φ from rfl,Cauchy.den]
  have a := Ldiff h θ φ
  rw [show L x y (rad x y θ)-L x y (rad x y φ) = _ from
    (eq_div_iff (mul_ne_zero p l)).mpr a]
  field_simp

theorem ctermJ (h : realPhase q x y) (θ φ : ℝ) :
    -2*realB x y * gap x y * (ell y / top x y) * J x y θ * J x y φ /
      pole (rad x y θ) (rad x y φ) * (Real.cos θ-Real.cos φ) =
     U x y θ * U x y φ * (c θ*c φ) * (R x y (rad x y φ)-R x y (rad x y θ)) := by
  have r := rad_pos h.1 y θ
  have t := rad_pos h.1 y φ
  have b := beta_pos h
  have p := pole_bottom h θ
  have l := pole_bottom h φ
  have u := no_pole h θ φ
  have z := slope h θ φ
  rw [Cauchy.slope] at z
  have bn := top_pos h.1 y
  rw [z,J,J,g,g,show pole (rad x y θ) (rad x y φ) = 1-rad x y θ*rad x y φ from rfl,Cauchy.den]
  have a := Rdiff h θ φ
  rw [show R x y (rad x y φ)-R x y (rad x y θ) = _ from
    (eq_div_iff (mul_ne_zero p l)).mpr a]
  field_simp

theorem dreal_eq (h : realPhase q x y) (n : ℕ) {θ φ : ℝ} (e : Real.cos θ ≠ Real.cos φ) :
    (n:ℝ)⁻¹*(U x y θ * U x y φ + V x y θ * V x y φ) / minus θ φ = dReal n x y θ φ := by
  have a : (U x y θ * U x y φ + V x y θ * V x y φ) * plus θ φ =
      U x y θ * U x y φ * plus θ φ + V x y θ*s θ*(V x y φ*c φ) +
      V x y θ*c θ*(V x y φ*s φ) := by unfold plus;ring
  rw [Vs h,Vc h,Vc h,Vs h] at a
  have ne : plus θ φ * minus θ φ ≠ 0 := by
    rw [plus_minus];exact div_ne_zero (sub_ne_zero.mpr e) two_ne_zero
  apply mul_right_cancel₀ ne
  rw [mul_comm (plus _ _),←mul_assoc,
    div_mul_cancel₀ _ (right_ne_zero_of_mul ne),mul_assoc,a,mul_comm (minus _ _),plus_minus]
  unfold dReal kappa plus
  simp only [div_eq_mul_inv]
  have m := dterm h e
  have k := dterm h (Ne.symm e)
  rw [←neg_sub (rad x y θ),←neg_sub (Real.cos θ),div_neg,mul_neg,neg_mul,neg_neg] at k
  simp only [div_eq_mul_inv] at m k
  linear_combination -(n:ℝ)⁻¹*(m+k)

theorem creal_eq (h : realPhase q x y) (n : ℕ) {θ φ : ℝ} (e : Real.cos θ ≠ Real.cos φ) :
    (n:ℝ)⁻¹*(V x y θ * U x y φ + U x y θ * V x y φ) / plus θ φ = cReal n x y θ φ := by
  have a : (V x y θ * U x y φ + U x y θ * V x y φ) * minus θ φ =
      V x y θ*c θ*(U x y φ*s φ) - V x y θ*s θ*(U x y φ*c φ) +
      U x y θ*c θ*(V x y φ*s φ) - U x y θ*s θ*(V x y φ*c φ) := by unfold minus;ring
  rw [Vs h,Vc h,Vc h,Vs h] at a
  have ne : plus θ φ * minus θ φ ≠ 0 := by
    rw [plus_minus];exact div_ne_zero (sub_ne_zero.mpr e) two_ne_zero
  apply mul_right_cancel₀ ne
  rw [←mul_assoc,div_mul_cancel₀ _ (left_ne_zero_of_mul ne),mul_assoc,a,plus_minus]
  unfold cReal kappa
  simp only [div_eq_mul_inv]
  have m := ctermF h θ φ
  have k := ctermJ h θ φ
  simp only [div_eq_mul_inv] at m k
  linear_combination -(n:ℝ)⁻¹*(m+k)

theorem d_real (h : realPhase q x y) (n : ℕ) {θ φ : ℝ} (e : Real.cos θ ≠ Real.cos φ) :
    mixedD n (phase θ) (alpha x y θ) (phase φ) (alpha x y φ) =
      -Complex.I * (dReal n x y θ φ:ℂ) := by
  rw [←dreal_eq h n e]
  exact dblock n θ φ _ _ _ _

theorem c_real (h : realPhase q x y) (n : ℕ) {θ φ : ℝ} (e : Real.cos θ ≠ Real.cos φ) :
    mixedC n (phase θ) (alpha x y θ) (phase φ) (alpha x y φ) =
      (cReal n x y θ φ:ℂ) := by
  rw [←creal_eq h n e]
  exact cblock n θ φ _ _ _ _

theorem d_ref (n : ℕ) {θ φ : ℝ} (e : Real.cos θ ≠ Real.cos φ) :
    mixedD n (phase θ) (E θ) (phase φ) (E φ) = -Complex.I * (refReal n θ φ:ℂ) := by
  have a := dblock n θ φ 1 0 1 0
  have ne : plus θ φ * minus θ φ ≠ 0 := by
    rw [plus_minus];exact div_ne_zero (sub_ne_zero.mpr e) two_ne_zero
  simp only [rotate,Complex.ofReal_one,Complex.ofReal_zero,mul_zero,sub_zero,mul_one,
    add_zero] at a
  rw [a,refReal]
  congr 2
  apply mul_right_cancel₀ ne
  rw [mul_comm (plus _ _) (minus _ _),←mul_assoc,div_mul_cancel₀ _ (right_ne_zero_of_mul ne),
    mul_comm (minus _ _),plus_minus]
  simp only [div_eq_mul_inv]
  field_simp

end
end LinIsing.UISDC.RealSpin.Curve
