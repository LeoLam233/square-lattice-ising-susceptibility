import IsingCommon.RealMixedTrace
import Mathlib.Analysis.Complex.Basic

/-!
# Vacuum overlap as a determinant modulus

Transpose followed by a single similarity sends the empty sector of each
family to its filled sector. We never have to choose signs of eigenvectors.
In the physical representation U will be the ordered product of the real
Jordan–Wigner generators. The mixed contraction proof uses neither a
Bogoliubov normal form nor a Pfaffian square-root convention.
-/
namespace LinIsing.UISDC.RealSpin.CAR
noncomputable section
open Matrix
open scoped Matrix BigOperators
variable {ι Ω : Type*} [Fintype Ω] [DecidableEq Ω]
def adjoint (X : ι → Op Ω) (i : ι) := (X i)ᴴ
variable {X Y : ι → Op Ω} {l : List ι}
theorem System.adj (h : System X) : System (adjoint X) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    simpa only [adjoint, Matrix.conjTranspose_mul, Matrix.conjTranspose_zero] using
      congrArg Matrix.conjTranspose (h.nilp i)
  · intro i
    simpa only [adjoint, Matrix.conjTranspose_conjTranspose, add_comm] using h.localCAR i
  · intro i j
    simpa only [adjoint, Matrix.conjTranspose_mul, Matrix.conjTranspose_neg] using
      congrArg Matrix.conjTranspose (h.skew j i)
  · intro i j hij
    simp only [adjoint, Matrix.conjTranspose_conjTranspose, h.mixed j i hij.symm, neg_neg]

theorem System.last_full (h : System X) (hl : l.Nodup) :
    (word X l)ᴴ * word X l = vacuum (adjoint X) l := by
  induction l with
  | nil => simp
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp hl
    have e : block (adjoint X) i = (X i)ᴴ * X i := by simp [block,adjoint]
    have f : block (adjoint X) i * word X l = word X l * block (adjoint X) i := by
      apply word_commute
      intro j hj
      have hij : j ≠ i := by rintro rfl; exact hi hj
      rw [e, ← mul_assoc (X j), h.mixed j i hij, neg_mul, mul_assoc (X i)ᴴ, h.skew i j,
        mul_neg, ← mul_assoc]
    have g := word_adjoint_commute f
    rw [block_self] at g
    rw [word_cons, vacuum_cons, Matrix.conjTranspose_mul, ← mul_assoc, mul_assoc (word X l)ᴴ,
      ← e, g, mul_assoc, ih hl]

structure Reverser (U : Op Ω) (X : ι → Op Ω) : Prop where
  trans : ∀ i, U * (X i)ᵀ = -(X i * U)
  adj : ∀ i, U * ((X i)ᴴ)ᵀ = -((X i)ᴴ * U)

omit [DecidableEq Ω] in
theorem Reverser.blocks {U : Op Ω} (f : Reverser U X) (i : ι) :
    U * (block X i)ᵀ = block (adjoint X) i * U := by
  unfold block adjoint
  rw [Matrix.transpose_mul, ← mul_assoc, f.adj, neg_mul, mul_assoc, f.trans,
    mul_neg, neg_neg, mul_assoc, Matrix.conjTranspose_conjTranspose]

theorem Reverser.vac {U : Op Ω} (f : Reverser U X) (h : System X) (hl : l.Nodup) :
    U * (vacuum X l)ᵀ = vacuum (adjoint X) l * U := by
  induction l with
  | nil => simp
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp hl
    rw [vacuum_cons, vacuum_cons, Matrix.transpose_mul, ← mul_assoc, ih hl, mul_assoc,
      f.blocks, ← mul_assoc, h.adj.block_vac hi]

theorem tr_complement {U V : Op Ω} (hu : V * U = 1) (hv : U * V = 1)
    (fx : Reverser U X) (fy : Reverser U Y) (hx : System X) (hy : System Y)
    (hl : l.Nodup) :
    (vacuum (adjoint X) l * vacuum (adjoint Y) l).trace =
    (vacuum X l * vacuum Y l).trace := by
  have e : U * (vacuum Y l * vacuum X l)ᵀ * V =
      vacuum (adjoint X) l * vacuum (adjoint Y) l := by
    rw [Matrix.transpose_mul, ← mul_assoc, fx.vac hx hl, mul_assoc (vacuum (adjoint X) l), fy.vac hy hl,
      mul_assoc, mul_assoc, hv, mul_one]
  rw [← e, Matrix.trace_mul_comm, ← mul_assoc, hu, one_mul, Matrix.trace_transpose,
    Matrix.trace_mul_comm]

omit [DecidableEq Ω] in
theorem trace_square (A : Op Ω) : (A * Aᴴ).trace = ((∑ i, ∑ j, ‖A i j‖^2 : ℝ) : ℂ) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.star_def, Complex.mul_conj', Complex.ofReal_sum, Complex.ofReal_pow]

theorem trace_product (hx : System X) (hy : System Y) (hl : l.Nodup) :
    ∃ r : ℝ, 0 ≤ r ∧ (vacuum X l * vacuum Y l).trace = (r:ℂ) := by
  let R := vacuum X l * vacuum Y l
  have e : (R * Rᴴ).trace = (vacuum X l * vacuum Y l).trace := by
    unfold R
    rw [Matrix.conjTranspose_mul, hy.vac_self hl, hx.vac_self hl, mul_assoc,
      ← mul_assoc (vacuum Y l), hy.vac_idem hl, ← mul_assoc, Matrix.trace_mul_comm,
      ← mul_assoc, hx.vac_idem hl]
  exact ⟨∑ i, ∑ j, ‖R i j‖^2, Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    sq_nonneg _, e.symm.trans (trace_square R)⟩

theorem overlap (hx : System X) (hy : System Y) (hl : l.Nodup)
    (hd : Fintype.card Ω = 2 ^ l.length)
    {U V : Op Ω} (hu : V * U = 1) (hv : U * V = 1) (fx : Reverser U X) (fy : Reverser U Y) :
    (vacuum X l * vacuum Y l).trace = (‖(word X l * (word Y l)ᴴ).trace‖ : ℂ) := by
  have hm : (word Y l)ᴴ * vacuum Y l = (word Y l)ᴴ := by
    simpa only [Matrix.conjTranspose_mul, hy.vac_self hl] using
      congrArg Matrix.conjTranspose (hy.first_vac hl)
  have h := mixed_rank_one (hx.vac_idem hl) (hx.unit_tr hl hd) (hy.vac_idem hl)
    (hy.unit_tr hl hd) (hx.first_vac hl) hm (hx.vac_self hl) (hy.vac_self hl)
  rw [Matrix.conjTranspose_conjTranspose, hx.last_full hl, hy.last_full hl,
    tr_complement hu hv fx fy hx hy hl, Complex.star_def, Complex.mul_conj'] at h
  obtain ⟨r,hr,er⟩ := trace_product hx hy hl
  rw [er, ← sq, ← Complex.ofReal_pow, ← Complex.ofReal_pow] at h
  rw [er, (sq_eq_sq₀ (norm_nonneg _) hr).mp (Complex.ofReal_injective h)]

theorem back_adjoint {n : ℕ} (Z : Fin n → Op Ω) : back (adjoint Z) = (front Z)ᴴ := by
  induction n with
  | zero => simp [back,front]
  | succ n ih =>
    rw [back_succ, front_succ, Matrix.conjTranspose_mul, ← ih]
    rfl

theorem overlap_det {n : ℕ} {A B : Fin n → Op Ω} (ha : System A) (hb : System B)
    (D : Matrix (Fin n) (Fin n) ℂ)
    (hd : ∀ i j, (B j)ᴴ * A i + A i * (B j)ᴴ = D i j • 1)
    (hcard : Fintype.card Ω = 2 ^ n)
    {U V : Op Ω} (hu : V * U = 1) (hv : U * V = 1) (fa : Reverser U A) (fb : Reverser U B) :
    (vacuum A (List.finRange n) * vacuum B (List.finRange n)).trace = (‖D.det‖ : ℂ) := by
  have e := trace_contract_exact A (adjoint B) D ha.skew hd hcard
  rw [back_adjoint] at e
  rw [overlap ha hb (List.nodup_finRange _) (by simp [hcard]) hu hv fa fb, ← e]
  simp only [word, List.ofFn_eq_map, front]

end
end LinIsing.UISDC.RealSpin.CAR
