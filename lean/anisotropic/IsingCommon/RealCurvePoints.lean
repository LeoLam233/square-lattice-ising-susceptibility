import IsingCommon.RealRootGrids

/-! The condensation kernel has no zero denominator, even on the signed
branch, and has a simple nonzero value for distinct roots. -/
namespace LinIsing.UISDC.RealSpin.Curve
noncomputable section
open External FormFactor

def point (x y θ : ℝ) : Point :=
  ⟨Real.sin (θ/2), Real.cos (θ/2), rad x y θ,
    Real.sqrt (2 * Real.sqrt (realB x y) * rad x y θ)⟩

variable {q : Phase} {x y : ℝ}

theorem beta_pos (h : realPhase q x y) : 0 < realB x y := by
  rw [beta_eq]
  exact mul_pos (B_pos h.1) (D_pos h.2.1)

theorem half_cos (θ : ℝ) :
    Real.cos (θ/2) ^ 2 - Real.sin (θ/2) ^ 2 = Real.cos θ := by
  have e := Real.cos_add (θ/2) (θ/2)
  rw [show θ/2+θ/2=θ by ring] at e
  rw [e,_root_.sq,_root_.sq]

theorem point_law (h : realPhase q x y) (θ : ℝ) :
    Dispersion (Real.sqrt (realB x y)) (G x y) (point x y θ) := by
  have b := beta_pos h
  have r := rad_pos h.1 y θ
  refine ⟨Real.sin_sq_add_cos_sq _,Real.sq_sqrt (by positivity),?_⟩
  simp only [point,G,Real.sq_sqrt b.le,half_cos]
  rw [beta_eq,←W_eq,←radial_W h]
  field_simp

theorem point_pos (h : realPhase q x y) (θ : ℝ) : 0 < (point x y θ).w := by
  have b := beta_pos h
  have r := rad_pos h.1 y θ
  simp only [point]
  positivity

theorem rad_eq_of_cos_eq (x y : ℝ) {θ φ : ℝ} (hc : Real.cos θ = Real.cos φ) :
    rad x y θ = rad x y φ := by simp only [rad,trueR,gamma,W_eq,hc]

theorem rad_cross (h : realPhase q x y) (θ φ : ℝ) :
    (rad x y θ - rad x y φ) * (1 - rad x y θ * rad x y φ) =
      2 * realB x y * rad x y θ * rad x y φ * (Real.cos θ - Real.cos φ) := by
  have e : ((rad x y θ)⁻¹+rad x y θ)/2 - ((rad x y φ)⁻¹+rad x y φ)/2 =
      -realB x y * (Real.cos θ - Real.cos φ) := by
    rw [radial_W h,radial_W h,W_eq,W_eq,beta_eq]; ring
  have r := (rad_pos h.1 y θ).ne'
  have s := (rad_pos h.1 y φ).ne'
  field_simp at e
  linear_combination -e

theorem no_pole (h : realPhase q x y) (θ φ : ℝ) :
    1 - rad x y θ * rad x y φ ≠ 0 := by
  intro e
  have a := rad_cross h θ φ
  rw [e,mul_zero] at a
  have c := sub_eq_zero.mp ((mul_eq_zero.mp a.symm).resolve_left
    (show 2 * realB x y * rad x y θ * rad x y φ ≠ 0 by
      have b := beta_pos h; have u := rad_pos h.1 y θ; have v := rad_pos h.1 y φ; positivity))
  rw [rad_eq_of_cos_eq x y c] at e
  apply mass_ne h φ
  rw [←radial_H h.1]
  have r := rad_pos h.1 y φ
  field_simp
  linarith

theorem phase_sep {θ φ : ℝ} (h : phase θ ≠ phase φ) :
    Real.sin (θ/2)*Real.cos (φ/2)-Real.cos (θ/2)*Real.sin (φ/2) ≠ 0 := by
  intro e
  have a : E θ * star (E φ) = star (E θ) * E φ := by
    rw [E_star,E_star,E,E,phase,phase]
    have t := congrArg Complex.ofReal e
    simp only [Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_zero] at t
    linear_combination 2*Complex.I*t
  apply h
  apply star_injective
  rw [←E_sq,←E_sq]
  have b := congrArg (fun z => E θ * z * E φ) a
  calc
    _ = E θ * (E θ * star (E φ)) * E φ := by
      rw [mul_assoc (E θ) (E θ * _),mul_assoc (E θ) (star _),mul_comm (star _),E_unit,
        mul_one,_root_.sq]
    _ = E θ * (star (E θ) * E φ) * E φ := b
    _ = _ := by rw [←mul_assoc _ (star _),E_unit,one_mul,_root_.sq]

theorem wick_grid (h : realPhase q x y) {ι : Type*} {θ : ι → ℝ}
    (hi : Function.Injective (fun i => phase (θ i))) :
    Wick.Four (K (fun i => point x y (θ i))) :=
  four (fun _ => point_law h _) (fun _ => (point_pos h _).ne')
    (fun _ _ => no_pole h _ _) (fun _ _ hne => phase_sep (hi.ne hne))

end
end LinIsing.UISDC.RealSpin.Curve
