import IsingCommon.RealRationalBlocks

/-! The reference Cauchy kernel is exactly a change of Fourier basis,
with no unknown determinant normalizing factor. -/
namespace LinIsing.UISDC.RealSpin.Curve
noncomputable section
open Spin Matrix
open scoped Matrix BigOperators

variable {n : ℕ} [NeZero n]

def fourier (θ : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i k => 2 * scale n * star (E (θ i)) * phase (θ i) ^ k.val

def refMat (θ φ : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => refReal n (θ i) (φ j)

theorem basis_entry (θ φ : Fin n → ℝ) (i j : Fin n) :
    (fourier θ * (fourier φ)ᴴ) i j = (n:ℂ)⁻¹ * (E (φ j) * star (E (θ i))) *
      geometric n (phase (θ i)*star (phase (φ j))) := by
  rw [Matrix.mul_apply,geometric,←Fin.sum_univ_eq_sum_range (fun k =>
    (phase (θ i)*star (phase (φ j)))^k) n,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [fourier,fourier,Matrix.of_apply,Matrix.conjTranspose_apply,Matrix.of_apply,
    star_mul,star_mul,star_mul,star_pow,star_star,star_ofNat,scale_star,mul_pow,
    ←scale_sq (NeZero.pos n)]
  ring

theorem unitary {θ : Fin n → ℝ}
    (hp : ∀ i j, (phase (θ i)*star (phase (θ j)))^n = 1)
    (hi : Function.Injective (fun i => phase (θ i))) :
    fourier θ * (fourier θ)ᴴ = 1 := by
  ext i j
  rw [basis_entry,Matrix.one_apply]
  by_cases e : i = j
  · subst j
    rw [phase_unit,geometric_one,E_unit,mul_one,inv_mul_cancel₀
      (show (n:ℂ)≠0 by exact_mod_cast NeZero.ne n)]
    simp
  · have k : phase (θ i) * star (phase (θ j)) ≠ 1 := by
      intro h
      apply e
      exact hi (mul_right_cancel₀ (right_ne_zero_of_mul_eq_one (phase_unit _))
        (h.trans (phase_unit _).symm))
    rw [geometric_zero (hp i j) k,mul_zero]
    simp [e]

theorem ref_entry {θ φ : Fin n → ℝ} (hp : ∀ i, phase (θ i)^n = 1)
    (ha : ∀ j, phase (φ j)^n = -1) (i j : Fin n) :
    (fourier θ * (fourier φ)ᴴ) i j = Complex.I * (refMat θ φ i j:ℂ) := by
  have u : (phase (θ i) * star (phase (φ j)))^n = -1 := by
    rw [mul_pow,←star_pow,hp,ha,star_neg,star_one,one_mul]
  have e := d_ref n (cos_opposite (hp i) (ha j))
  rw [mixedD] at e
  have a : -star (phase (φ j)) * phase (θ i) * star (E (φ j)) * E (θ i) -
      E (φ j) * star (E (θ i)) = -2 * (E (φ j) * star (E (θ i))) := by
    calc
      _ = -(star (phase (φ j))*star (E (φ j))) * (phase (θ i)*E (θ i)) -
          E (φ j)*star (E (θ i)) := by ring
      _ = _ := by rw [E_conj_align,←E_align];ring
  rw [a] at e
  rw [basis_entry,geometric_odd u,mul_comm (phase _),refMat,Matrix.of_apply,←neg_neg Complex.I,
    neg_mul,←e]
  ring

theorem ref_orthogonal {θ φ : Fin n → ℝ} (hp : ∀ i, phase (θ i)^n = 1)
    (ha : ∀ j, phase (φ j)^n = -1) (hi : Function.Injective (fun i => phase (θ i)))
    (hj : Function.Injective (fun i => phase (φ i))) :
    (refMat θ φ)ᵀ * refMat θ φ = 1 := by
  have u : (fourier θ)ᴴ * fourier θ = 1 := mul_eq_one_comm.mp (unitary
    (fun i j => by rw [mul_pow,←star_pow,hp,hp,star_one,one_mul]) hi)
  have t : fourier φ * (fourier φ)ᴴ = 1 := unitary
    (fun i j => by rw [mul_pow,←star_pow,ha,ha,star_neg,star_one,neg_mul_neg,one_mul]) hj
  have a : (fourier θ * (fourier φ)ᴴ)ᴴ * (fourier θ * (fourier φ)ᴴ) = 1 := by
    rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,mul_assoc,←mul_assoc
      (fourier θ)ᴴ,u,one_mul,t]
  ext i j
  apply Complex.ofReal_injective
  have b := congrArg (fun m => m i j) a
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,ref_entry hp ha,Matrix.one_apply,
    star_mul,Complex.star_def,Complex.conj_ofReal,Complex.conj_I] at b
  rw [Matrix.mul_apply,Matrix.one_apply,Complex.ofReal_sum]
  simp only [Matrix.transpose_apply,Complex.ofReal_mul,apply_ite Complex.ofReal,
    Complex.ofReal_one,Complex.ofReal_zero,←b]
  apply Finset.sum_congr rfl
  intro k _
  linear_combination (refMat θ φ k i:ℂ)*(refMat θ φ k j:ℂ)*Complex.I_sq

theorem ref_abs_det {θ φ : Fin n → ℝ} (hp : ∀ i, phase (θ i)^n = 1)
    (ha : ∀ j, phase (φ j)^n = -1) (hi : Function.Injective (fun i => phase (θ i)))
    (hj : Function.Injective (fun j => phase (φ j))) :
    |(refMat θ φ).det| = 1 := by
  have t := congrArg Matrix.det (ref_orthogonal hp ha hi hj)
  rw [Matrix.det_mul,Matrix.det_transpose,Matrix.det_one,←_root_.sq] at t
  rw [←Real.sqrt_sq_eq_abs,t,Real.sqrt_one]

end
end LinIsing.UISDC.RealSpin.Curve
