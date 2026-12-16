import IsingCommon.RealFiniteSpectrum

/-! Simultaneous change of basis in the reference and physical determinants.
The rows at zero and π are supplied by only one basis vector each. -/
namespace LinIsing.UISDC.RealSpin.Curve
noncomputable section
open Matrix
open scoped BigOperators Matrix

theorem U_congr (x y : ℝ) {θ ψ : ℝ} (e : Real.cos θ = Real.cos ψ) :
    U x y θ = U x y ψ := by
  simp only [U,H,mass,trueH,External.gamma,W_eq,e]

theorem end_congr (x y : ℝ) (b : Bool) {θ ψ : ℝ} (e : Real.cos θ = Real.cos ψ) :
    endFactor x y b θ = endFactor x y b ψ := by
  rw [endFactor,endFactor,U_congr x y e,rad_eq_of_cos_eq x y e]

namespace Fan
variable {m n : ℕ} [NeZero m] [NeZero n] (u : Fan m n)

def row (b : Bool) : Matrix (Fin n) (Fin m) ℝ :=
  Matrix.of fun i k => if Real.cos (u.θ i) = u.A b k then halfBasis b (u.θ i) else 0
def col (b : Bool) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun k i => if Real.cos (u.φ i) = u.B k then halfBasis (!b) (u.φ i) else 0

def rotL : Matrix (Fin n) (Fin m ⊕ Fin m) ℝ :=
  Matrix.of fun i k => Sum.elim (u.row true i) (u.row false i) k
def rotR : Matrix (Fin m ⊕ Fin m) (Fin n) ℝ :=
  Matrix.of fun k i => Sum.elim (fun l => u.col true l i) (fun l => u.col false l i) k

def rotateBlocks (V : Bool → Matrix (Fin m) (Fin m) ℝ) :=
  u.rotL * Matrix.fromBlocks (V true) 0 0 (V false) * u.rotR

theorem rotate_expand (V : Bool → Matrix (Fin m) (Fin m) ℝ) :
    u.rotateBlocks V =
      u.row true * V true * u.col true + u.row false * V false * u.col false := by
  ext i j
  simp only [rotateBlocks,Matrix.mul_apply,Matrix.add_apply,Fintype.sum_sum_type,
    rotL,rotR,Matrix.of_apply,Sum.elim_inl,Sum.elim_inr,Matrix.fromBlocks_apply₁₁,
    Matrix.fromBlocks_apply₁₂,Matrix.fromBlocks_apply₂₁,Matrix.fromBlocks_apply₂₂,
    Matrix.zero_apply,mul_zero,Finset.sum_const_zero,add_zero,zero_add]

def rotationDet := (u.rotL.submatrix u.e id).det * (u.rotR.submatrix id u.e).det

theorem rotate_det (V : Bool → Matrix (Fin m) (Fin m) ℝ) :
    (u.rotateBlocks V).det = u.rotationDet * ((V true).det * (V false).det) := by
  have e := Matrix.det_reindex_self u.e.symm (u.rotateBlocks V)
  rw [Matrix.reindex_apply,Equiv.symm_symm] at e
  rw [←e,rotateBlocks,Matrix.submatrix_mul _ _ u.e id u.e Function.bijective_id,
    Matrix.submatrix_mul _ _ u.e id id Function.bijective_id,Matrix.submatrix_id_id,
    Matrix.det_mul,Matrix.det_mul,Matrix.det_fromBlocks_zero₂₁,rotationDet]
  ring

theorem row_support (b : Bool) (i : Fin n) :
    halfBasis b (u.θ i) = 0 ∨ ∃ k, Real.cos (u.θ i) = u.A b k := by
  obtain ⟨k,rfl⟩ := u.e.surjective i
  cases k with
  | inl k =>
    change halfBasis b (u.θ (u.l k)) = 0 ∨ ∃ a, Real.cos (u.θ (u.l k)) = u.A b a
    by_cases t : k=0
    · subst k
      cases b
      · exact Or.inr ⟨_,u.cos_l _⟩
      · exact Or.inl (by rw [u.lzero];exact s_zero)
    · exact Or.inr ⟨k,by rw [A,u.X_ne _ t]⟩
  | inr k =>
    change halfBasis b (u.θ (u.r k)) = 0 ∨ ∃ a, Real.cos (u.θ (u.r k)) = u.A b a
    by_cases t : k=0
    · subst k
      cases b
      · exact Or.inl (by rw [u.rzero];exact c_pi)
      · exact Or.inr ⟨_,u.cos_r _⟩
    · exact Or.inr ⟨k,by rw [A,u.X_ne _ t,u.lneg t,Real.cos_neg]⟩

theorem col_support (j : Fin n) : ∃ k, Real.cos (u.φ j) = u.B k := by
  obtain ⟨k,rfl⟩ := u.e.surjective j
  cases k with
  | inl k => exact ⟨k,rfl⟩
  | inr k => exact ⟨k,by rw [u.anti,Real.cos_neg];rfl⟩

def block (b : Bool) (v : ℝ → ℝ → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j => v (u.X b i) (u.Y j)

theorem row_mul (b : Bool) (v : ℝ → ℝ → ℝ)
    (hv : ∀ {a a'},Real.cos a = Real.cos a' → ∀ t, v a t = v a' t)
    (i : Fin n) (j : Fin m) :
    (u.row b * u.block b v) i j = halfBasis b (u.θ i) * v (u.θ i) (u.Y j) := by
  rw [Matrix.mul_apply]
  rcases u.row_support b i with z|⟨k,e⟩
  · simp [row,z]
  rw [Finset.sum_eq_single k]
  · simp only [row,block,Matrix.of_apply,e,ite_true,hv (show Real.cos (u.X b k) =
      Real.cos (u.θ i) from e.symm)]
  · intro a _ ne
    have z : Real.cos (u.θ i) ≠ u.A b a := e ▸ (u.ainj b).ne ne.symm
    simp [row,z]
  · simp

theorem block_entry (b : Bool) (v : ℝ → ℝ → ℝ)
    (hv : ∀ {a a'},Real.cos a = Real.cos a' → ∀ t, v a t = v a' t)
    (hw : ∀ {t t'},Real.cos t = Real.cos t' → ∀ a, v a t = v a t')
    (i j : Fin n) :
    (u.row b * u.block b v * u.col b) i j =
      halfBasis b (u.θ i) * v (u.θ i) (u.φ j) * halfBasis (!b) (u.φ j) := by
  obtain ⟨k,e⟩ := u.col_support j
  rw [Matrix.mul_apply,Finset.sum_eq_single k]
  · rw [u.row_mul b v hv]
    simp only [col,Matrix.of_apply,e,ite_true,hw (show Real.cos (u.Y k) =
      Real.cos (u.φ j) from e.symm)]
  · intro a _ ne
    have z : Real.cos (u.φ j) ≠ u.B a := e ▸ u.binj.ne ne.symm
    simp [col,z]
  · simp

end Fan
end
end LinIsing.UISDC.RealSpin.Curve
