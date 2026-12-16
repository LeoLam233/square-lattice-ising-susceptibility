import IsingCommon.RealRankOne
import Mathlib.Data.List.Sublists
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination

/-!
# Finite CAR on the spin configuration space

Every occupancy projector is a word applied to a single vacuum projector.
A list expansion suffices: no choice of a Fock basis or square root of an
overlap is needed. The order in the adjoint word reverses by itself.
-/
namespace LinIsing.UISDC.RealSpin.CAR
noncomputable section
open Matrix
open scoped Matrix
variable {ι Ω : Type*} [Fintype Ω] [DecidableEq Ω]
abbrev Op (Ω : Type*) := Matrix Ω Ω ℂ

structure System (X : ι → Op Ω) : Prop where
  nilp : ∀ i, X i * X i = 0
  localCAR : ∀ i, X i * (X i)ᴴ + (X i)ᴴ * X i = 1
  skew : ∀ i j, X i * X j = -(X j * X i)
  mixed : ∀ i j, i ≠ j → X i * (X j)ᴴ = -((X j)ᴴ * X i)

def word (X : ι → Op Ω) (l : List ι) := (l.map X).prod
def block (X : ι → Op Ω) (i : ι) := X i * (X i)ᴴ
def vacuum (X : ι → Op Ω) (l : List ι) := word (block X) l
def sector (X : ι → Op Ω) (P : Op Ω) (l : List ι) := (word X l)ᴴ * P * word X l

variable {X : ι → Op Ω} {i j : ι} {l : List ι}

@[simp] theorem word_nil (X : ι → Op Ω) : word X [] = 1 := rfl
@[simp] theorem word_cons (X : ι → Op Ω) (i : ι) (l : List ι) :
    word X (i :: l) = X i * word X l := rfl
@[simp] theorem vacuum_nil (X : ι → Op Ω) : vacuum X [] = 1 := rfl
@[simp] theorem vacuum_cons (X : ι → Op Ω) (i : ι) (l : List ι) :
    vacuum X (i :: l) = block X i * vacuum X l := rfl

theorem word_commute (T : Op Ω) (h : ∀ i ∈ l, T * X i = X i * T) :
    T * word X l = word X l * T := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [word_cons, ← mul_assoc, h i (by simp), mul_assoc,
      ih (fun j hj => h j (by simp [hj])), ← mul_assoc]

omit [DecidableEq Ω] in
theorem word_adjoint_commute {T U : Op Ω} (h : T * U = U * T) : Uᴴ * Tᴴ = Tᴴ * Uᴴ := by
  simpa only [Matrix.conjTranspose_mul] using congrArg Matrix.conjTranspose h

omit [DecidableEq Ω] in
theorem block_self (X : ι → Op Ω) (i : ι) : (block X i)ᴴ = block X i := by
  simp [block]

namespace System
variable (h : System X)
include h

theorem block_act (i : ι) : block X i * X i = X i := by
  have e := congrArg (fun z => X i * z) (h.localCAR i)
  simpa only [block, mul_add, ← mul_assoc, h.nilp, zero_mul, zero_add, mul_one] using e

theorem block_idem (i : ι) : block X i * block X i = block X i := by
  change block X i * (X i * (X i)ᴴ) = _
  rw [← mul_assoc, h.block_act]
  rfl

theorem block_comm (hij : i ≠ j) : X i * block X j = block X j * X i := by
  unfold block
  rw [← mul_assoc, h.skew, neg_mul, mul_assoc, h.mixed i j hij, mul_neg, neg_neg, mul_assoc]

theorem vac_comm (hi : i ∉ l) : X i * vacuum X l = vacuum X l * X i :=
  word_commute _ (fun j hj => h.block_comm (by rintro rfl; exact hi hj))

theorem adj_vac_comm (hi : i ∉ l) : (X i)ᴴ * vacuum X l = vacuum X l * (X i)ᴴ := by
  apply word_commute
  intro j hj
  have e := word_adjoint_commute (h.block_comm (i:=i) (j:=j) (by rintro rfl; exact hi hj))
  rw [block_self] at e
  exact e.symm

theorem block_vac (hi : i ∉ l) : block X i * vacuum X l = vacuum X l * block X i := by
  unfold block
  rw [mul_assoc, h.adj_vac_comm hi, ← mul_assoc, h.vac_comm hi, mul_assoc]

theorem vac_self (hl : l.Nodup) : (vacuum X l)ᴴ = vacuum X l := by
  induction l with
  | nil => simp
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp hl
    rw [vacuum_cons, Matrix.conjTranspose_mul, block_self, ih hl, h.block_vac hi]

theorem vac_idem (hl : l.Nodup) : vacuum X l * vacuum X l = vacuum X l := by
  induction l with
  | nil => simp
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp hl
    rw [vacuum_cons, mul_assoc, ← mul_assoc (vacuum X l), ← h.block_vac hi,
      mul_assoc (block X i), ih hl, ← mul_assoc, h.block_idem]

theorem kill (hi : i ∈ l) : X i * vacuum X l = 0 := by
  induction l with
  | nil => simp at hi
  | cons j l ih =>
    rw [vacuum_cons, ← mul_assoc]
    rcases eq_or_ne i j with rfl|hne
    · rw [block, ← mul_assoc, h.nilp, zero_mul, zero_mul]
    · rw [h.block_comm hne, mul_assoc, ih ((List.mem_cons.mp hi).resolve_left hne), mul_zero]

theorem kill_adj (hl : l.Nodup) (hi : i ∈ l) : vacuum X l * (X i)ᴴ = 0 := by
  simpa only [Matrix.conjTranspose_mul, h.vac_self hl, Matrix.conjTranspose_zero] using
    congrArg Matrix.conjTranspose (h.kill hi)

theorem first_full (hl : l.Nodup) : word X l * (word X l)ᴴ = vacuum X l := by
  induction l with
  | nil => simp
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp hl
    rw [word_cons, Matrix.conjTranspose_mul, mul_assoc, ← mul_assoc (word X l),
      ih hl, ← h.adj_vac_comm hi, ← mul_assoc]
    rfl

theorem first_vac (hl : l.Nodup) : vacuum X l * word X l = word X l := by
  induction l with
  | nil => simp
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp hl
    rw [vacuum_cons, word_cons, mul_assoc, ← mul_assoc (vacuum X l), ← h.vac_comm hi,
      mul_assoc (X i), ih hl, ← mul_assoc, h.block_act]

theorem split (hi : i ∉ l) :
    vacuum X l = vacuum X (i :: l) + (X i)ᴴ * vacuum X (i :: l) * X i := by
  rw [vacuum_cons, mul_assoc, mul_assoc (block X i), ← h.vac_comm hi,
    ← mul_assoc (block X i), h.block_act, ← mul_assoc, ← add_mul]
  change vacuum X l = (X i * (X i)ᴴ + (X i)ᴴ * X i) * vacuum X l
  rw [h.localCAR, one_mul]

theorem tr_cons (hi : i ∉ l) :
    (vacuum X l).trace = 2 * (vacuum X (i :: l)).trace := by
  have eq := congrArg Matrix.trace (h.split hi)
  rw [Matrix.trace_add, Matrix.trace_mul_comm, ← mul_assoc, ← block] at eq
  simpa only [vacuum_cons, ← mul_assoc, h.block_idem, two_mul] using eq

theorem tr_vac (hl : l.Nodup) :
    (2 : ℂ) ^ l.length * (vacuum X l).trace = Fintype.card Ω := by
  induction l with
  | nil => simp
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp hl
    rw [List.length_cons, pow_succ, mul_assoc, ← h.tr_cons hi, ih hl]

theorem unit_tr (hl : l.Nodup) (hd : Fintype.card Ω = 2 ^ l.length) :
    (vacuum X l).trace = 1 := by
  apply mul_left_cancel₀ (show (2:ℂ)^l.length ≠ 0 from pow_ne_zero _ two_ne_zero)
  rw [h.tr_vac hl, hd, mul_one]
  norm_cast

theorem resolution (hl : l.Nodup) :
    (l.sublists'.map (sector X (vacuum X l))).sum = 1 := by
  induction l with
  | nil => simp [sector]
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp hl
    have f (s : List ι) : sector X (vacuum X l) s =
        sector X (vacuum X (i::l)) s + sector X (vacuum X (i::l)) (i::s) := by
      unfold sector
      rw [h.split hi, word_cons, Matrix.conjTranspose_mul, mul_add, add_mul]
      simp only [mul_assoc]
    rw [List.sublists'_cons, List.map_append, List.sum_append, List.map_map]
    have q := ih hl
    rw [funext f, List.sum_map_add] at q
    exact q

end System
end
end LinIsing.UISDC.RealSpin.CAR
