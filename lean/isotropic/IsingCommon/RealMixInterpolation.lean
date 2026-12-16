import IsingCommon.RealFanWeights

/-! Each reflection sector solves one reciprocal interpolation problem.
The two signs and endpoint weights are fixed by the Fourier reference. -/
namespace LinIsing.UISDC.RealSpin.Curve
noncomputable section
open External Spin
open scoped BigOperators
variable {q : Phase} {x y : ℝ}

theorem kappa_pos (h : realPhase q x y) (n : ℕ) [NeZero n] : 0 < kappa n x y :=
  div_pos (mul_pos (mul_pos (by norm_num) (beta_pos h)) (gap_pos h))
    (Nat.cast_pos.mpr (NeZero.pos n))
theorem diag_ne (h : realPhase q x y) (θ : ℝ) : 1-rad x y θ^2 ≠ 0 := by
  rw [_root_.sq];exact no_pole h _ _

namespace Fan
variable {m n : ℕ} [NeZero m] [NeZero n] (u : Fan m n)

theorem prod_ratio (h : realPhase q x y) (b : Bool) :
    (ell y / endRad x y b) * ((∏ i,u.ry x y i)/(∏ i,u.rx x y b i)) = u.vacuumScale x y := by
  rw [u.prod_rx h,vacuumScale]
  have hb := end_pos h b
  have ha := end_pos h (!b)
  have hl := ell_pos y
  have hp := u.collective_pos h
  field_simp
  rw [←end_mul h b]
  ring

theorem node_transformed (h : realPhase q x y) (b : Bool) (i : Fin m) :
    Cauchy.value (u.rx x y b) (u.ry x y) i / Cauchy.node (u.rx x y b) i =
      endSign b * 2 / n * mult i * halfBasis b (u.X b i)^2 *
      (2*realB x y * (u.rx x y b i)^2 / (1 - (u.rx x y b i)^2)) *
      ((∏ j,u.ry x y j)/(∏ j,u.rx x y b j)) *
      (pole (endRad x y (!b)) (u.rx x y b i) * u.ratio x y (u.rx x y b i)) := by
  rw [Cauchy.node_ratio (x:=u.rx x y b) (y:=u.ry x y) (u:=u.A b) (v:=u.B)
    (mul_pos two_pos (beta_pos h)).ne' (fun _ => (rad_pos h.1 _ _).ne')
    (fun _ => (rad_pos h.1 _ _).ne') (u.rx_inj h b) (u.ainj b)
    (fun _ _ => slope h _ _) (fun _ _ => slope h _ _) (fun _ _ => no_pole h _ _)
    (fun _ _ => no_pole h _ _),u.node_formula,u.rev_ratio h]

theorem amp_mul (h : realPhase q x y) (θ ψ : ℝ) :
    u.amp x y θ * u.amp x y ψ = kappa n x y * u.vacuumScale x y *
      (u.leg x y θ * u.leg x y ψ) := by
  rw [amp,amp,mul_mul_mul_comm,←_root_.sq,Real.sq_sqrt
    (mul_pos (kappa_pos h _) (u.scale_pos h)).le]

theorem mix_coeff (h : realPhase q x y) (θ : ℝ) (b : Bool) (i : Fin m) :
    u.amp x y θ * u.amp x y (u.X b i) * mult i * halfBasis b (u.X b i)^2 *
      endFactor x y b (u.X b i) / pole (rad x y θ) (u.rx x y b i) =
    endSign b * (ell y / endRad x y b) * endFactor x y (!b) θ *
      Cauchy.coeff (u.rx x y b) (u.ry x y) (rad x y θ) i := by
  rw [u.amp_mul h,Cauchy.coeff,u.node_transformed h,u.rev_ratio h,←u.prod_ratio h b]
  have d : gap x y * rad x y (u.X b i) * U x y (u.X b i) * endFactor x y b (u.X b i) =
      u.rx x y b i ^ 2 / (1-u.rx x y b i ^ 2) * pole (endRad x y (!b)) (u.rx x y b i) := by
    have e := diag_ne h (u.X b i)
    have k := pole_end h b (u.X b i)
    rw [endFactor,rx]
    field_simp
    linear_combination rad x y (u.X b i)^2 * factor_end h b (u.X b i)
  have l : endFactor x y (!b) θ * pole (endRad x y (!b)) (rad x y θ) = rad x y θ * U x y θ :=
    div_mul_cancel₀ _ (pole_end h (!b) θ)
  have he : endSign b ^ 2 = 1 := by cases b <;>norm_num [endSign]
  rw [show 1 - rad x y θ * u.rx x y b i = pole (rad x y θ) (u.rx x y b i) from rfl]
  unfold kappa leg
  calc
    _ = (4 * realB x y / n * ((ell y / endRad x y b) * ((∏ j,u.ry x y j)/(∏ j,u.rx x y b j))) *
        (endFactor x y (!b) θ * pole (endRad x y (!b)) (rad x y θ)) *
        u.ratio x y (rad x y θ) * (gap x y * rad x y (u.X b i) * U x y (u.X b i) *
          endFactor x y b (u.X b i)) * u.ratio x y (u.rx x y b i) * mult i *
        halfBasis b (u.X b i)^2 / pole (rad x y θ) (u.rx x y b i)) * endSign b ^ 2 := by
      rw [he,l,mul_one]
      simp only [rx,div_eq_mul_inv]
      ring
    _ = _ := by
      rw [d]
      simp only [div_eq_mul_inv]
      ring

theorem mix_half_sum (h : realPhase q x y) (θ : ℝ) (b : Bool) (j : Fin m) :
    ∑ i, u.amp x y θ * u.amp x y (u.X b i) * mult i * halfBasis b (u.X b i)^2 *
      endFactor x y b (u.X b i) / pole (rad x y θ) (u.rx x y b i) *
      (u.rx x y b i-u.ry x y j)⁻¹ =
    endSign b * (ell y / endRad x y b) * endFactor x y (!b) θ *
      (1-rad x y θ*u.ry x y j)⁻¹ := by
  simp only [u.mix_coeff h]
  simp only [mul_assoc,←Finset.mul_sum]
  rw [Cauchy.inverse_row _ _ (u.rx_inj h b) (u.rx_ry_ne h b) (rad_pos h.1 _ _).ne'
    (fun _ => no_pole h _ _) (fun _ => no_pole h _ _)]

end Fan
end
end LinIsing.UISDC.RealSpin.Curve
