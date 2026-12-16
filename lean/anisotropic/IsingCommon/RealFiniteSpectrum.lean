import IsingCommon.RealMixRows
import IsingCommon.RealSpectralReadout

/-! The full real finite cylinder formula in signed occupation
variables, up to explicit normalization by the real Cauchy determinant. -/
namespace LinIsing.UISDC.RealSpin.Curve
noncomputable section
open External Spin Matrix FormFactor RealPlane
open scoped BigOperators Matrix
variable {m n : ℕ} [NeZero m] [NeZero n] {q : Phase} {x y : ℝ}

namespace Fan
variable (u : Fan m n)

def dMat (x y : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => dReal n x y (u.θ i) (u.φ j)
def DC (x y : ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => -Complex.I * (dReal n x y (u.θ i) (u.φ j):ℂ)
def CC (x y : ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => (cReal n x y (u.θ i) (u.φ j):ℂ)
def points (x y : ℝ) (i : Fin n) := point x y (u.θ i)

theorem d_exact (h : realPhase q x y) (i j : Fin n) :
    u.DC x y i j = mixedD n (phase (u.θ i)) (alpha x y (u.θ i)) (phase (u.φ j))
      (alpha x y (u.φ j)) := (d_real h n (cos_opposite (u.hp i) (u.ha j))).symm

theorem c_exact (h : realPhase q x y) (i j : Fin n) :
    u.CC x y i j = mixedC n (phase (u.θ i)) (alpha x y (u.θ i)) (phase (u.φ j))
      (alpha x y (u.φ j)) := (c_real h n (cos_opposite (u.hp i) (u.ha j))).symm

theorem imag (x y : ℝ) : (u.DC x y)ᴴ = -(u.DC x y)ᵀ := by
  ext i j
  simp [DC]

theorem det_eq (x y : ℝ) : ‖(u.DC x y).det‖ = |(u.dMat x y).det| := by
  have a : u.DC x y = -Complex.I • Complex.ofRealHom.mapMatrix (u.dMat x y) := by
    ext i j; rfl
  rw [a,Matrix.det_smul,←RingHom.map_det,norm_mul,norm_pow,norm_neg,Complex.norm_I,one_pow,
    one_mul]
  change ‖((u.dMat x y).det:ℂ)‖ = _
  rw [Complex.norm_real,Real.norm_eq_abs]

theorem skew_eq (h : realPhase q x y) (i j : Fin n) :
    mixing (u.W x y) (u.points x y) i j =
      -Complex.I * (u.skew x y (u.θ i) (u.θ j):ℂ) := by
  rw [mixing,Matrix.of_apply,K,points,points,skew,←u.W_sqrt h i,←u.W_sqrt h j]
  simp only [kernel,diff,den,point,s,c,pole,Complex.ofReal_div,Complex.ofReal_mul]
  ring

theorem mixing_identity (h : realPhase q x y) :
    mixing (u.W x y) (u.points x y) * u.DC x y = u.CC x y := by
  ext i j
  rw [Matrix.mul_apply,CC,Matrix.of_apply,←u.mixing_sum h,Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [u.skew_eq h,DC,Matrix.of_apply,Complex.ofReal_mul,Complex.ofReal_neg]
  linear_combination (u.skew x y (u.θ i) (u.θ k):ℂ) *
    (dReal n x y (u.θ k) (u.φ j):ℂ) * Complex.I_sq

end Fan

def evenFan (w : ℕ) := fan (m:=w+2) (n:=len w) (by unfold len; omega)
def signedWave (x y : ℝ) (w a k : ℕ) (t : List (Fin (len w))) : ℂ :=
  ((lambda ((evenFan w).rp x y) / lambda ((evenFan w).ra x y) *
    (t.map ((evenFan w).rp x y)).prod : ℝ):ℂ)^a *
      (t.map (fun i => phase ((evenFan w).θ i))).prod^k

theorem signed_spectrum (h : realPhase q x y) (w a : ℕ) (b : ℤ)
    (hd : ((evenFan w).dMat x y).det ≠ 0) :
    (cylinderPair x y (a,b) w:ℂ) = ∑ t ∈ lists (len w), if Even t.length then
      signedWave x y w a (b:Side w).val t * ((|((evenFan w).dMat x y).det| *
        weight ((evenFan w).W x y) ((evenFan w).points x y) t:ℝ):ℂ) else 0 := by
  let u := evenFan w
  have d : (u.DC x y).det ≠ 0 := norm_ne_zero_iff.mp ((u.det_eq x y).symm ▸ abs_ne_zero.mpr hd)
  have t := Grid.signed_readout (antiGrid h w) (perGrid h w) a (b:Side w).val
    (u.d_exact h) (u.c_exact h) d (u.imag x y) (u.W_pos h)
    (wick_grid h u.pi) (u.mixing_identity h)
  rw [u.det_eq] at t
  rw [(cylinder_readout h w a b).2]
  exact t

end
end LinIsing.UISDC.RealSpin.Curve
