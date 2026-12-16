import IsingCommon.RealSwitchWeights

/-! The exact pair identities accompanying the zero-mode toggle. -/
namespace LinIsing.UISDC.RealSpin.Curve
noncomputable section
open External
open scoped BigOperators
variable {m n : ℕ} [NeZero m] [NeZero n] {q : Phase} {x y : ℝ}

theorem pair_zero (h : realPhase .high x y) (θ : ℝ) :
    4*realB x y*rad x y θ*Real.sin ((0-θ)/2)^2 =
      (1-top x y*rad x y θ)*(1-trueR x y 0*rad x y θ) := by
  rw [cross_base h,zero_sub,neg_div,Real.sin_neg,neg_sq,←s_sq,s]
  ring

namespace Fan
variable (u : Fan m n)

theorem Kp_zero (h : realPhase .high x y) {i : Fin n} (hi : i ≠ u.z) :
    u.Kp x y u.z i = u.rp x y u.z *
      (1-u.rt x y u.z*u.rp x y i) / (1-u.rp x y u.z*u.rp x y i) := by
  have t : 0 < 1 - u.rp x y u.z*u.rp x y i := pole_positive h _ (u.theta_ne hi)
  have a : 4*realB x y * u.rp x y i * Real.sin ((0-u.θ i)/2)^2 =
      (1-u.rp x y u.z*u.rp x y i)*(1-u.rt x y u.z*u.rp x y i) := by
    rw [u.rp_zero,u.rt_zero]; exact pair_zero h _
  rw [Kp,matrixPair,pair,u.angle_zero]
  field_simp
  linear_combination u.rp x y u.z * a

theorem Kt_zero (h : realPhase .high x y) {i : Fin n} (hi : i ≠ u.z) :
    u.Kt x y u.z i = u.rt x y u.z *
      (1-u.rp x y u.z*u.rp x y i) / (1-u.rt x y u.z*u.rp x y i) := by
  have t := pole_small (u.rt_small h u.z) (u.rt_small h i) (u.rt_pos _ _ i)
  rw [u.rt_rp x y hi] at t
  have a : 4*realB x y * u.rp x y i * Real.sin ((0-u.θ i)/2)^2 =
      (1-u.rp x y u.z*u.rp x y i)*(1-u.rt x y u.z*u.rp x y i) := by
    rw [u.rp_zero,u.rt_zero]; exact pair_zero h _
  rw [Kt,matrixPair,pair,u.angle_zero,u.rt_rp x y hi]
  field_simp
  linear_combination u.rt x y u.z * a

theorem K_switch (h : realPhase .high x y) {i : Fin n} (hi : i ≠ u.z) :
    u.Kp x y u.z i * u.Kt x y u.z i = 1 := by
  have t := pole_small (u.rt_small h u.z) (u.rt_small h i) (u.rt_pos _ _ i)
  rw [u.rt_rp x y hi] at t
  have k : 0 < 1 - u.rp x y u.z*u.rp x y i := pole_positive h _ (u.theta_ne hi)
  rw [u.Kp_zero h hi,u.Kt_zero h hi]
  field_simp
  rw [u.z_inv h]
  have a := u.rp_pos h.1 y u.z
  field_simp

theorem K_rest (x y : ℝ) {i j : Fin n} (hi : i ≠ u.z) (hj : j ≠ u.z) :
    u.Kp x y i j = u.Kt x y i j := by
  rw [Kp,Kt,matrixPair,matrixPair,u.rt_rp x y hi,u.rt_rp x y hj]

theorem W_switch (h : realPhase .high x y) {i : Fin n} (hi : i ≠ u.z) :
    u.Ws x y i = u.Wt x y i * u.Kt x y u.z i := by
  have a : 0 < 1 - u.rp x y i*u.rp x y u.z := by
    rw [mul_comm]
    exact pole_positive h _ (u.theta_ne hi)
  have b := pole_small (u.rt_small h i) (u.rt_small h u.z) (u.rt_pos _ _ _)
  rw [u.rt_rp x y hi] at b
  have k := u.rp_pos h.1 y u.z
  rw [u.Kt_zero h hi,Ws,Wt,density,density,u.rt_rp x y hi,eta,eta,
    u.rev_signed,u.rev_true,abs_mul,abs_mul,abs_of_pos a,abs_of_pos b]
  rw [show scaleRatio (u.rt x y) (u.ra x y) = u.fs x y * u.rp x y u.z from
    u.scale_switch h,fs,mul_comm (u.rt x y u.z),mul_comm (u.rp x y u.z)]
  simp only [div_eq_mul_inv]
  calc
    _ = (2 * Real.sqrt (realB x y) * u.rp x y i * scaleRatio (u.rp x y) (u.ra x y) *
          ((1 - u.rp x y i * u.rp x y u.z) * |u.reduced x y (u.rp x y i)| *
            (Cauchy.rev (u.ra x y) (u.rp x y i))⁻¹) *
          ((n:ℝ) * |1 - u.rp x y i ^ 2|)⁻¹) * (u.rp x y u.z * u.rt x y u.z) *
        ((1-u.rp x y i*u.rt x y u.z) * (1-u.rp x y i*u.rt x y u.z)⁻¹) := by
      rw [mul_inv_cancel₀ b.ne',u.z_inv h,mul_inv_cancel₀ k.ne',mul_one,mul_one]
    _ = _ := by ring

theorem wt_positive (h : realPhase q x y) (i : Fin n) : 0 < u.Wt x y i := by
  have a : 0 < Cauchy.rev (u.rt x y) (u.rt x y i) := Finset.prod_pos (s:=Finset.univ)
    (fun j _ => pole_small (u.rt_small h i) (u.rt_small h j) (u.rt_pos x y j))
  have b : 0 < Cauchy.rev (u.ra x y) (u.rt x y i) := Finset.prod_pos (s:=Finset.univ)
    (fun j _ => pole_small (u.rt_small h i) (u.ra_small h j) (u.ra_pos h.1 y j))
  have t : 0 < |1-u.rt x y i ^ 2| := by
    rw [_root_.sq]
    exact abs_pos.mpr (pole_small (u.rt_small h _) (u.rt_small h _) (u.rt_pos _ _ _)).ne'
  rw [Wt,density,eta,abs_of_pos a]
  exact div_pos (mul_pos (mul_pos (mul_pos (mul_pos two_pos (Real.sqrt_pos.mpr (beta_pos h)))
    (u.rt_pos _ _ _)) (u.ft_pos h)) (div_pos a b)) (mul_pos (Nat.cast_pos.mpr (NeZero.pos n)) t)

end Fan
end
end LinIsing.UISDC.RealSpin.Curve
