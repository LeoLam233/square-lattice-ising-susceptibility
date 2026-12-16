import IsingCommon.RealQuadrature
import IsingCommon.RealNodeRatio

/-! Signed one-body factors. The product over common interior nodes
avoids taking a square root of a negative signed endpoint factor. -/
namespace LinIsing.UISDC.RealSpin.Curve
noncomputable section
open External Spin Finset
open scoped BigOperators Real

variable {q : Phase} {x y : ℝ}

theorem pole_end (h : realPhase q x y) (b : Bool) (θ : ℝ) :
    pole (endRad x y b) (rad x y θ) ≠ 0 := by
  cases b
  · exact pole_bottom h _
  · exact pole_top h _

theorem end_mul (h : realPhase q x y) (b : Bool) :
    endRad x y b * endRad x y (!b) = ell y^2 := by
  cases b <;> simp only [endRad,Bool.not_true,Bool.not_false]
  · rw [mul_comm];exact endpoint_mul h.1 y
  · exact endpoint_mul h.1 y

theorem end_pos (h : realPhase q x y) (b : Bool) : 0 < endRad x y b := by
  cases b
  · exact bottom_pos h
  · exact top_pos h.1 _

theorem factor_end (h : realPhase q x y) (b : Bool) (θ : ℝ) :
    U x y θ ^ 2 * (gap x y * (1 - rad x y θ ^ 2)) =
      pole (endRad x y b) (rad x y θ) * pole (endRad x y (!b)) (rad x y θ) := by
  rw [u_factor h]
  cases b <;> simp [endRad,mul_comm]

theorem rad_neg (x y θ : ℝ) : rad x y (-θ) = rad x y θ :=
  rad_eq_of_cos_eq x y (Real.cos_neg θ)
theorem U_neg (x y θ : ℝ) : U x y (-θ) = U x y θ := by
  simp only [U,H,mass,trueH,gamma,W_eq,Real.cos_neg]
theorem endFactor_neg (x y : ℝ) (b : Bool) (θ : ℝ) :
    endFactor x y b (-θ) = endFactor x y b θ := by rw [endFactor,endFactor,rad_neg,U_neg]

theorem rad_small (h : realPhase q x y) {θ : ℝ} (he : Real.cos θ ≠ 1) :
    rad x y θ < 1 := by simpa [rad,he] using trueR_lt h θ

theorem pole_positive (h : realPhase q x y) (θ : ℝ) {φ : ℝ} (he : Real.cos φ ≠ 1) :
    0 < pole (rad x y θ) (rad x y φ) := by
  have t := rad_small h he
  have u := rad_pos h.1 y φ
  unfold pole
  by_cases e : Real.cos θ = 1
  · have a := rad_cross h θ φ
    rw [e] at a
    have k : 0 < 1-Real.cos φ := sub_pos.mpr ((Real.cos_le_one φ).lt_of_ne he)
    have b := beta_pos h
    have r := rad_pos h.1 y θ
    have d : 0 < (rad x y θ-rad x y φ)*(1-rad x y θ*rad x y φ) := by rw [a];positivity
    rcases lt_or_ge (rad x y φ) (rad x y θ) with f|f
    · exact pos_of_mul_pos_right d (sub_nonneg.mpr f.le)
    · exact sub_pos.mpr (lt_of_le_of_lt (mul_le_of_le_one_left u.le (f.trans t.le)) t)
  · exact sub_pos.mpr (lt_of_le_of_lt (mul_le_of_le_one_left u.le (rad_small h e).le) t)

namespace Fan
variable {m n : ℕ} [NeZero m] [NeZero n] (u : Fan m n)

def rp (x y : ℝ) (i : Fin n) := rad x y (u.θ i)
def ra (x y : ℝ) (i : Fin n) := rad x y (u.φ i)
def rx (x y : ℝ) (b : Bool) (i : Fin m) := rad x y (u.X b i)
def ry (x y : ℝ) (i : Fin m) := rad x y (u.Y i)
def collective (x y : ℝ) := ∏ i ∈ univ.erase 0, u.rx x y false i
def interior (x y t : ℝ) := ∏ i ∈ univ.erase 0, pole t (u.rx x y false i)
def ratio (x y t : ℝ) := u.interior x y t / Cauchy.rev (u.ry x y) t
def vacuumScale (x y : ℝ) := (∏ i,u.ry x y i) / (ell y * u.collective x y)
def leg (x y θ : ℝ) := rad x y θ * U x y θ * u.ratio x y (rad x y θ)
def amp (x y θ : ℝ) := Real.sqrt (kappa n x y * u.vacuumScale x y) * u.leg x y θ
def W (x y : ℝ) (i : Fin n) := (u.amp x y (u.θ i) / (point x y (u.θ i)).w)^2

theorem amplitude_neg (x y θ : ℝ) : u.amp x y (-θ) = u.amp x y θ := by
  simp only [amp,leg,U_neg,rad_neg]

theorem rx_zero (h : realPhase q x y) (b : Bool) :
    u.rx x y b 0 = endRad x y (!b) := by
  cases b <;> simp [rx,X_0,rad_zero,rad_pi h,endRad]

theorem rx_common (x y : ℝ) (b : Bool) {i : Fin m} (hi : i ≠ 0) :
    u.rx x y b i = u.rx x y false i := by rw [rx,rx,X_ne _ _ hi,X_E]

theorem rx_inj (h : realPhase q x y) (b : Bool) : Function.Injective (u.rx x y b) :=
  fun _ _ e => by_contra fun a => rad_sep h ((u.ainj b).ne a) e

theorem ry_inj (h : realPhase q x y) : Function.Injective (u.ry x y) :=
  fun _ _ e => by_contra fun a => rad_sep h (u.binj.ne a) e

theorem rx_ry_ne (h : realPhase q x y) (b : Bool) (i j : Fin m) :
    u.rx x y b i ≠ u.ry x y j := rad_sep h (u.AB b i j)

theorem X_nonzero {i : Fin m} (hi : i ≠ 0) : Real.cos (u.X false i) ≠ 1 := by
  intro e
  apply hi
  apply u.ainj false
  simp [A,e,X_0]

theorem Y_nonzero (j : Fin m) : Real.cos (u.Y j) ≠ 1 := by
  intro e
  have k := u.ha (u.l j)
  rw [Y] at e
  rw [(phase_one _).mpr e,one_pow] at k
  norm_num at k

theorem prod_rx (h : realPhase q x y) (b : Bool) :
    ∏ i,u.rx x y b i = endRad x y (!b) * u.collective x y := by
  rw [←Finset.mul_prod_erase _ _ (mem_univ (0:Fin m)),u.rx_zero h]
  congr 1
  exact Finset.prod_congr rfl fun _ e => u.rx_common x y b (mem_erase.mp e).1

theorem rev_rx (h : realPhase q x y) (b : Bool) (t : ℝ) :
    Cauchy.rev (u.rx x y b) t = pole (endRad x y (!b)) t * u.interior x y t := by
  rw [Cauchy.rev,←Finset.mul_prod_erase _ _ (mem_univ (0:Fin m)),u.rx_zero h,
    mul_comm t,pole]
  congr 1
  exact Finset.prod_congr rfl fun _ e => by rw [u.rx_common x y b (mem_erase.mp e).1,pole]

theorem rev_ratio (h : realPhase q x y) (b : Bool) (t : ℝ) :
    Cauchy.rev (u.rx x y b) t / Cauchy.rev (u.ry x y) t =
      pole (endRad x y (!b)) t * u.ratio x y t := by
  rw [u.rev_rx h,ratio,mul_div_assoc]

theorem revQ_pos (h : realPhase q x y) (θ : ℝ) :
    0 < Cauchy.rev (u.ry x y) (rad x y θ) :=
  Finset.prod_pos (fun j _ => pole_positive h θ (u.Y_nonzero j))

theorem ratio_pos (h : realPhase q x y) (θ : ℝ) : 0 < u.ratio x y (rad x y θ) :=
  div_pos (Finset.prod_pos (fun _ e => pole_positive h θ (u.X_nonzero (mem_erase.mp e).1)))
    (u.revQ_pos h θ)

theorem collective_pos (h : realPhase q x y) : 0 < u.collective x y :=
  Finset.prod_pos (fun _ _ => rad_pos h.1 _ _)

theorem scale_pos (h : realPhase q x y) : 0 < u.vacuumScale x y :=
  div_pos (Finset.prod_pos (fun _ _ => rad_pos h.1 _ _)) (mul_pos (ell_pos y) (u.collective_pos h))

theorem amp_pos (h : realPhase q x y) (θ : ℝ) : 0 < u.amp x y θ :=
  mul_pos (Real.sqrt_pos.mpr (mul_pos (div_pos (mul_pos (mul_pos (by norm_num) (beta_pos h))
    (gap_pos h)) (Nat.cast_pos.mpr (NeZero.pos n))) (u.scale_pos h)))
    (mul_pos (mul_pos (rad_pos h.1 y θ) (U_pos h θ)) (u.ratio_pos h θ))

theorem W_pos (h : realPhase q x y) (i : Fin n) : 0 < u.W x y i :=
  pow_pos (div_pos (u.amp_pos h _) (point_pos h _)) _

theorem W_sqrt (h : realPhase q x y) (i : Fin n) :
    Real.sqrt (u.W x y i) * (point x y (u.θ i)).w = u.amp x y (u.θ i) := by
  rw [W,Real.sqrt_sq (div_pos (u.amp_pos h _) (point_pos h _)).le,
    div_mul_cancel₀ _ (point_pos h _).ne']

end Fan
end
end LinIsing.UISDC.RealSpin.Curve
