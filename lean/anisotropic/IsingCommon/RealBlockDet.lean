import IsingCommon.RealBlockChange

/-! The two reflection-block determinants, relative to the Fourier reference. -/
namespace LinIsing.UISDC.RealSpin.Curve
noncomputable section
open External Matrix
open scoped BigOperators Matrix
variable {m n : ℕ} [NeZero m] [NeZero n] {q : Phase} {x y : ℝ}

def refBlock (n : ℕ) (θ φ : ℝ) := 2/(n:ℝ)*(Real.cos θ-Real.cos φ)⁻¹
def physBlock (n : ℕ) (x y : ℝ) (b : Bool) (θ φ : ℝ) :=
  kappa n x y * (endFactor x y b θ * (endFactor x y (!b) φ * (rad x y θ - rad x y φ)⁻¹))
def pref (x y : ℝ) (b : Bool) (θ : ℝ) := U x y θ / pole (endRad x y b) (rad x y θ)

theorem physBlock_left (n : ℕ) (x y : ℝ) (b : Bool) {θ ψ : ℝ} (e : Real.cos θ = Real.cos ψ)
    (φ : ℝ) : physBlock n x y b θ φ = physBlock n x y b ψ φ := by
  rw [physBlock,physBlock,end_congr x y b e,rad_eq_of_cos_eq x y e]
theorem physBlock_right (n : ℕ) (x y : ℝ) (b : Bool) {θ ψ : ℝ} (e : Real.cos θ = Real.cos ψ)
    (φ : ℝ) : physBlock n x y b φ θ = physBlock n x y b φ ψ := by
  rw [physBlock,physBlock,end_congr x y (!b) e,rad_eq_of_cos_eq x y e]

theorem end_pref (x y : ℝ) (b : Bool) (θ : ℝ) :
    endFactor x y b θ = rad x y θ * pref x y b θ := by rw [endFactor,pref,mul_div_assoc]

namespace Fan
variable (u : Fan m n)
def prefactor (x y : ℝ) (b : Bool) :=
  gap x y ^ m * (∏ i,pref x y b (u.X b i)) * ∏ j,pref x y (!b) (u.Y j)
def refB (b : Bool) := u.block b (refBlock n)
def physB (x y : ℝ) (b : Bool) := u.block b (physBlock n x y b)

theorem reference : refMat u.θ u.φ = u.rotateBlocks u.refB := by
  rw [u.rotate_expand]
  ext i j
  have e (b : Bool) := u.block_entry b (refBlock n) (fun a _ => by rw [refBlock,refBlock,a])
    (fun a _ => by rw [refBlock,refBlock,a]) i j
  rw [Matrix.add_apply,refB,refB,e,e,refMat,Matrix.of_apply,refReal,plus]
  simp only [refBlock,halfBasis,Bool.not_false,Bool.not_true,div_eq_mul_inv]
  ring

theorem dispersion (x y : ℝ) : u.dMat x y = u.rotateBlocks (u.physB x y) := by
  rw [u.rotate_expand]
  ext i j
  have e (b : Bool) := u.block_entry b _ (physBlock_left n x y b) (physBlock_right n x y b) i j
  rw [Matrix.add_apply,physB,physB,e,e,dMat,Matrix.of_apply,dReal]
  change _ = s _ * (kappa n x y * (f x y _ * (g x y _ * _))) * c _ +
       c _ * (kappa n x y * (g x y _ * (f x y _ * _))) * s _
  rw [F,J,J,F]
  ring

theorem refB_det (b : Bool) :
    (u.refB b).det = (2/(n:ℝ))^m * (Cauchy.mat (u.A b) u.B).det := by
  have e : u.refB b = (2/(n:ℝ)) • Cauchy.mat (u.A b) u.B := by ext i j;rfl
  rw [e,Matrix.det_smul,Fintype.card_fin]

theorem physB_det (x y : ℝ) (b : Bool) :
    (u.physB x y b).det = (kappa n x y)^m *
      (((∏ i,u.rx x y b i)*(∏ i,pref x y b (u.X b i))) *
       (((∏ j,u.ry x y j)*(∏ j,pref x y (!b) (u.Y j))) *
        (Cauchy.mat (u.rx x y b) (u.ry x y)).det)) := by
  have e : u.physB x y b = kappa n x y •
      (Matrix.of fun i j => endFactor x y b (u.X b i) * (endFactor x y (!b) (u.Y j) *
        Cauchy.mat (u.rx x y b) (u.ry x y) i j)) := by ext i j;rfl
  rw [e,Matrix.det_smul,Fintype.card_fin,Cauchy.scaled]
  simp only [end_pref,Finset.prod_mul_distrib,rx,ry]

theorem block_ratio (h : realPhase q x y) (b : Bool) :
    (u.physB x y b).det *
      (Cauchy.pairs Cauchy.den (u.rx x y b) * Cauchy.pairs Cauchy.den (u.ry x y)) =
      (u.refB b).det * u.prefactor x y b * Cauchy.crossRev (u.rx x y b) (u.ry x y) := by
  have a := Cauchy.ratio (2 * realB x y) (u.rx x y b) (u.ry x y) (u.A b) u.B
    (mul_pos two_pos (beta_pos h)).ne' (fun _ => (rad_pos h.1 _ _).ne')
    (fun _ => (rad_pos h.1 _ _).ne') (u.rx_ry_ne h b) (u.AB b) (fun _ _ => no_pole h _ _)
    (fun _ _ => slope h _ _) (fun _ _ => slope h _ _) (fun _ _ => slope h _ _)
  have k : kappa n x y = (2/(n:ℝ)) * (2*realB x y) * gap x y := by rw [kappa];ring
  rw [u.physB_det,u.refB_det,prefactor,k,mul_pow,mul_pow]
  linear_combination -(2/(n:ℝ))^m * gap x y ^ m * (∏ i,pref x y b (u.X b i)) *
    (∏ i,pref x y (!b) (u.Y i)) * a

theorem both_ratio (h : realPhase q x y) :
    (u.dMat x y).det *
      (Cauchy.pairs Cauchy.den (u.rx x y true) * Cauchy.pairs Cauchy.den (u.rx x y false) *
        Cauchy.pairs Cauchy.den (u.ry x y)^2) =
    (refMat u.θ u.φ).det * (u.prefactor x y true * u.prefactor x y false) *
      (Cauchy.crossRev (u.rx x y true) (u.ry x y) * Cauchy.crossRev (u.rx x y false) (u.ry x y)) := by
  rw [u.dispersion,u.reference,u.rotate_det,u.rotate_det]
  have a := congrArg₂ (· * ·) (u.block_ratio h true) (u.block_ratio h false)
  linear_combination u.rotationDet * a

end Fan
end
end LinIsing.UISDC.RealSpin.Curve
