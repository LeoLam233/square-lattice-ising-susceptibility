import IsingCommon.RealSpectralCurve

/-! Explicit half-angle phase with a positive real square root. -/
namespace LinIsing.UISDC.RealSpin.Curve
noncomputable section
open External Spin
open scoped BigOperators

def U (x y θ : ℝ) := Real.sqrt ((1 + H x y θ / mass x y θ)/2)
def V (x y θ : ℝ) := -(B x * Real.sin θ) / (2*mass x y θ*U x y θ)
def turn (x y θ : ℝ) : ℂ := (U x y θ:ℂ) - Complex.I * V x y θ
def alpha (x y θ : ℝ) := E θ * turn x y θ

variable {q : Phase} {x y : ℝ}

theorem phase_star (θ : ℝ) : star (phase θ) = (Real.cos θ:ℂ) + Complex.I*Real.sin θ := by
  rw [phase,Complex.star_def,map_sub,map_mul,Complex.conj_ofReal,Complex.conj_I,Complex.conj_ofReal,
    neg_mul,sub_neg_eq_add]

theorem phase_as_exp (θ : ℝ) : phase θ = Complex.exp (-(θ:ℂ)*Complex.I) := by
  rw [Complex.exp_mul_I,Complex.cos_neg,Complex.sin_neg,←Complex.ofReal_cos,←Complex.ofReal_sin,
    phase]
  ring

theorem E_exp (θ : ℝ) : E θ = Complex.exp (((θ/2:ℝ):ℂ)*Complex.I) := by
  rw [Complex.exp_mul_I,←Complex.ofReal_cos,←Complex.ofReal_sin,E,mul_comm Complex.I]

theorem phase_unit (θ : ℝ) : phase θ * star (phase θ) = 1 := by
  rw [phase_star,phase,mul_comm,←sq_sub_sq,mul_pow,Complex.I_sq]
  have h : (Real.sin θ:ℂ)^2 + (Real.cos θ:ℂ)^2 = 1 := by
    exact_mod_cast Real.sin_sq_add_cos_sq θ
  linear_combination h

theorem E_star (θ : ℝ) : star (E θ) = phase (θ/2) := by
  rw [E,Complex.star_def,map_add,map_mul,Complex.conj_ofReal,Complex.conj_I,Complex.conj_ofReal,
    neg_mul,←sub_eq_add_neg,phase]

theorem E_unit (θ : ℝ) : E θ * star (E θ) = 1 := by
  rw [E_star,show E θ = star (phase (θ/2)) by rw [phase_star];rfl,mul_comm,phase_unit]

theorem E_sq (θ : ℝ) : E θ ^ 2 = star (phase θ) := by
  rw [E_exp,phase_as_exp,Complex.star_def,←Complex.exp_conj,_root_.sq,←Complex.exp_add]
  congr 1
  simp only [map_mul,map_neg,Complex.conj_ofReal,Complex.conj_I,Complex.ofReal_div,
    Complex.ofReal_ofNat]
  ring

theorem E_align (θ : ℝ) : star (E θ) = phase θ * E θ := by
  apply mul_left_cancel₀ (left_ne_zero_of_mul_eq_one (E_unit θ))
  rw [E_unit,mul_left_comm,←_root_.sq,E_sq,phase_unit]

theorem U_pos (h : realPhase q x y) (θ : ℝ) : 0 < U x y θ :=
  Real.sqrt_pos.mpr (half_pos (by linarith [ratio_gt h θ]))

theorem U_sq (h : realPhase q x y) (θ : ℝ) :
    U x y θ ^ 2 = (1+H x y θ / mass x y θ)/2 :=
  Real.sq_sqrt (half_pos (by linarith [ratio_gt h θ] :
    0 < 1 + H x y θ / mass x y θ)).le

theorem V_sq (h : realPhase q x y) (θ : ℝ) :
    V x y θ ^ 2 = (1-H x y θ / mass x y θ)/2 := by
  have hm := mass_ne h θ
  have hu := (U_pos h θ).ne'
  rw [V,div_pow,neg_sq]
  apply (div_eq_iff (pow_ne_zero _ (mul_ne_zero (mul_ne_zero two_ne_zero hm) hu))).mpr
  rw [mul_pow (2*mass x y θ),U_sq h]
  field_simp
  linear_combination mass_formula h θ

theorem UV_unit (h : realPhase q x y) (θ : ℝ) : U x y θ ^ 2 + V x y θ ^ 2 = 1 := by
  rw [U_sq h,V_sq h]
  ring

theorem turn_star (x y θ : ℝ) :
    star (turn x y θ) = (U x y θ:ℂ) + Complex.I*V x y θ := by
  simp [turn]

theorem turn_unit (h : realPhase q x y) (θ : ℝ) : turn x y θ * star (turn x y θ) = 1 := by
  rw [turn_star,turn,mul_comm,←sq_sub_sq,mul_pow,Complex.I_sq,neg_one_mul,sub_neg_eq_add]
  exact_mod_cast UV_unit h θ

theorem alpha_unit (h : realPhase q x y) (θ : ℝ) : alpha x y θ * star (alpha x y θ) = 1 := by
  rw [alpha,star_mul,mul_comm (star (turn _ _ _)),mul_mul_mul_comm,E_unit,turn_unit h,one_mul]

theorem turn_square (h : realPhase q x y) (θ : ℝ) :
    (mass x y θ:ℂ) * turn x y θ ^ 2 = (H x y θ:ℂ) + Complex.I * ((B x * Real.sin θ:ℝ):ℂ) := by
  have hm := mass_ne h θ
  have hu := (U_pos h θ).ne'
  have e : mass x y θ * (U x y θ ^ 2 - V x y θ ^ 2) = H x y θ := by
    rw [U_sq h,V_sq h]
    field_simp
    ring
  have f : -(2*mass x y θ*U x y θ*V x y θ) = B x * Real.sin θ := by
    rw [V]
    field_simp
  have a : (mass x y θ:ℂ) * ((U x y θ:ℂ)^2 - (V x y θ:ℂ)^2) = (H x y θ:ℂ) := by
    exact_mod_cast e
  have b : -(2*(mass x y θ:ℂ)*U x y θ*V x y θ) = ((B x*Real.sin θ:ℝ):ℂ) := by
    exact_mod_cast f
  rw [turn,←a,←b]
  linear_combination (mass x y θ:ℂ) * (V x y θ:ℂ)^2 * Complex.I_sq

theorem diagonal_term (hx : 0 < x) (y θ : ℝ) :
    diagonalTerm (coupleX x hx) (coupleY y) (phase θ) = (realW x y θ:ℂ) := by
  rw [diagonalTerm,coupleX_c,coupleX_s,coupleY_c,coupleY_s,phase_star,phase,W_eq,
    A,B,C,D,Real.cosh_two_mul y,Real.sinh_two_mul y]
  push_cast
  ring

theorem phase_term (hx : 0 < x) (y θ : ℝ) :
    phaseTerm (coupleX x hx) (coupleY y) (phase θ) =
      (H x y θ:ℂ) + Complex.I * ((B x * Real.sin θ:ℝ):ℂ) := by
  rw [phaseTerm,coupleX_c,coupleX_s,coupleY_c,coupleY_s,phase_star,phase,H,
    A,B,C,D,Real.cosh_two_mul y,Real.sinh_two_mul y]
  simp only [Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_pow,
    Complex.ofReal_div,Complex.ofReal_ofNat,Complex.ofReal_one]
  have e : (Real.cosh y:ℂ)^2 - (Real.sinh y:ℂ)^2 = 1 := by
    exact_mod_cast Real.cosh_sq_sub_sinh_sq y
  linear_combination Complex.I * Real.sin θ * (Real.sinh (2*x):ℂ)⁻¹ * e

theorem shell (h : realPhase q x y) (θ : ℝ) :
    Shell (coupleX x h.1) (coupleY y) (phase θ) (alpha x y θ) (rad x y θ) := by
  refine ⟨by simp,Complex.ofReal_ne_zero.mpr (rad_pos h.1 y θ).ne',?_,?_⟩
  · rw [diagonal_term,←radial_W h]
    push_cast
    rfl
  · rw [phase_term,←turn_square h,alpha,mul_pow,E_sq,←radial_H h.1]
    push_cast
    ring

end
end LinIsing.UISDC.RealSpin.Curve
