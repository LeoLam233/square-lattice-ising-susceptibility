import IsingCommon.RealCylinderCoordinates

/-! Removing the signed zero mode: below the critical product its
radial coordinate is inverted, and all other nodes stay fixed. -/
namespace LinIsing.UISDC.RealSpin.Curve
noncomputable section
open External Spin Finset
open scoped BigOperators
variable {m n : ℕ} [NeZero m] [NeZero n] {q : Phase} {x y : ℝ}

theorem sign_axis (h : realPhase q x y) :
    (q = .high → H x y 0 < 0) ∧ (q = .low → 0 < H x y 0) := by
  have a : (A x * D y)^2 - (B x*C y)^2 = D y^2 - B x^2 := by
    linear_combination D y^2 * AB h.1 - B x^2 * CD y
  have b : B x * realP x y = D y := by
    have hs := Real.sinh_pos_iff.mpr (show 0<2*x by linarith [h.1])
    rw [B,realP,D]
    field_simp
  have u := mul_pos (A_pos h.1) (D_pos h.2.1)
  have v := mul_pos (B_pos h.1) (C_pos y)
  have d := B_pos h.1
  have e := D_pos h.2.1
  rw [H,Real.cos_zero,mul_one]
  constructor
  · rintro rfl
    have k : realP x y < 1 := h.2.2.2
    have t : D y < B x := by rw [←b];exact mul_lt_of_lt_one_right d k
    nlinarith
  · rintro rfl
    have k : 1 < realP x y := h.2.2
    have t : B x < D y := by rw [←b];exact lt_mul_of_one_lt_right d k
    nlinarith

theorem axes_mass (h : realPhase q x y) : trueH x y 0 = |H x y 0| := by
  have a : trueH x y 0 ^ 2 = realW x y 0 ^ 2-1 := by
    rw [←trueMass,←trueW h]
    have e := (trueR_pos x y 0).ne'
    field_simp
    ring
  have b := leg_sq h.1 y 0
  rw [Real.sin_zero,mul_zero,zero_pow (by decide),add_zero] at b
  rw [←Real.sqrt_sq (trueH_pos h 0).le,a,←b,Real.sqrt_sq_eq_abs]

theorem axis_high (h : realPhase .high x y) : trueR x y 0 = (top x y)⁻¹ := by
  have a := axes_mass h
  rw [abs_of_neg ((sign_axis h).1 rfl),←trueMass] at a
  have b := radial_H h.1 y 0
  simp [rad_zero,mass] at b
  have c := radial_W h 0
  rw [rad_zero,←trueW h] at c
  linarith

theorem axis_low (h : realPhase .low x y) : trueR x y 0 = top x y := by
  have a := axes_mass h
  rw [abs_of_pos ((sign_axis h).2 rfl),←trueMass] at a
  have b := radial_H h.1 y 0
  simp [rad_zero,mass] at b
  have c := radial_W h 0
  rw [rad_zero,←trueW h] at c
  linarith

theorem low_rad (h : realPhase .low x y) (θ : ℝ) : rad x y θ = trueR x y θ := by
  by_cases e : Real.cos θ = 1
  · rw [rad_eq_of_cos_eq x y (e.trans Real.cos_zero.symm),rad_zero,←axis_low h]
    simp only [trueR,gamma,W_eq,Real.cos_zero,e]
  · simp [rad,e]

theorem pole_small {t r : ℝ} (ht : t < 1) (hr : r < 1) (h : 0 < r) :
    0 < 1-t*r :=
  sub_pos.mpr (lt_of_le_of_lt (mul_le_of_le_one_left h.le ht.le) hr)

theorem cross_base (h : realPhase .high x y) (θ : ℝ) :
    (1-top x y * rad x y θ) * (1-trueR x y 0 * rad x y θ) =
      2 * realB x y * rad x y θ * (1 - Real.cos θ) := by
  have a := rad_cross h 0 θ
  rw [rad_zero,Real.cos_zero] at a
  rw [axis_high h]
  have b := top_pos h.1 y
  field_simp
  linear_combination a

namespace Fan
variable (u : Fan m n)

def z := u.l 0
def rest := univ.erase u.z
def rt (x y : ℝ) (i : Fin n) := trueR x y (u.θ i)

theorem angle_zero : u.θ u.z = 0 := u.lzero
theorem rp_zero (x y : ℝ) : u.rp x y u.z = top x y := by rw [rp,u.angle_zero,rad_zero]
theorem rt_zero (x y : ℝ) : u.rt x y u.z = trueR x y 0 := by rw [rt,u.angle_zero]
theorem z_inv (h : realPhase .high x y) : u.rt x y u.z = (u.rp x y u.z)⁻¹ := by
  rw [u.rp_zero,u.rt_zero,axis_high h]
theorem theta_ne {i : Fin n} (e : i ≠ u.z) : Real.cos (u.θ i) ≠ 1 := by
  intro a
  apply e
  apply u.pi
  change phase (u.θ i) = phase (u.θ u.z)
  rw [u.angle_zero,(phase_one _).mpr a,(phase_one _).mpr Real.cos_zero]

theorem rt_rp (x y : ℝ) {i : Fin n} (e : i ≠ u.z) :
    u.rt x y i = u.rp x y i := by simp [rt,rp,rad,u.theta_ne e]

theorem rp_pos (hx : 0 < x) (y : ℝ) (i : Fin n) : 0 < u.rp x y i := rad_pos hx _ _
theorem ra_pos (hx : 0 < x) (y : ℝ) (i : Fin n) : 0 < u.ra x y i := rad_pos hx _ _
theorem rt_pos (x y : ℝ) (i : Fin n) : 0 < u.rt x y i := trueR_pos _ _ _
theorem rt_small (h : realPhase q x y) (i : Fin n) : u.rt x y i < 1 := trueR_lt h _
theorem angleA_ne (j : Fin n) : Real.cos (u.φ j) ≠ 1 := by
  intro e
  have a := u.ha j
  rw [(phase_one _).mpr e,one_pow] at a
  norm_num at a

theorem ra_eq (x y : ℝ) (i : Fin n) : u.ra x y i = trueR x y (u.φ i) := by
  simp [ra,rad,u.angleA_ne]

theorem ra_small (h : realPhase q x y) (i : Fin n) : u.ra x y i < 1 := by
  rw [u.ra_eq]
  exact trueR_lt h _

theorem rpr (h : realPhase q x y) (t : ℝ) (ht : t < 1)
    (i : Fin n) (hi : i ∈ u.rest) : 0 < 1-t*u.rp x y i :=
  pole_small ht (rad_small h (u.theta_ne (mem_erase.mp hi).1)) (u.rp_pos h.1 _ i)

end Fan
end
end LinIsing.UISDC.RealSpin.Curve
