import IsingCommon.RealReplicaMean
import Mathlib.Tactic.LinearCombination

/-!
The four copies at one vertex. These are unscaled Hadamard coordinates.
The minus sign in W is essential: on Ising rows XY=ZW, so also XYZW≥0.
Sign flips of the pair (X,Y), (X,Z) or (X,W) are permutations of the
sixteen original rows. Thus a nonzero row moment has equal parities.
-/
namespace LinIsing.UISDC.RealSpin.Four
noncomputable section
open Replica
open scoped BigOperators

abbrev Row := (Bool × Bool) × (Bool × Bool)
def b (t : Bool) : ℝ := if t then 1 else -1
def X (r : Row) := b r.1.1 + b r.1.2 + (b r.2.1 + b r.2.2)
def Y (r : Row) := b r.1.1 + b r.1.2 - (b r.2.1 + b r.2.2)
def Z (r : Row) := b r.1.1 - b r.1.2 + (b r.2.1 - b r.2.2)
def W (r : Row) := -(b r.1.1 - b r.1.2 - (b r.2.1 - b r.2.2))

theorem b_not (t : Bool) : b (!t) = -b t := by cases t <;> simp [b]
theorem b_sq (t : Bool) : b t ^ 2 = 1 := by cases t <;> norm_num [b]

theorem rows_nonneg (r : Row) : 0 ≤ X r * Y r * Z r * W r := by
  have h : X r * Y r = Z r * W r := by
    unfold X Y Z W
    linear_combination 2 * b_sq r.1.1 + 2 * b_sq r.1.2 - 2 * b_sq r.2.1 - 2 * b_sq r.2.2
  rw [h, mul_assoc, ← sq]
  exact sq_nonneg _

def swapY (r : Row) : Row := ((!r.1.2, !r.1.1), (!r.2.2, !r.2.1))
def swapZ (r : Row) : Row := ((!r.2.1, !r.2.2), (!r.1.1, !r.1.2))
def swapW (r : Row) : Row := ((!r.2.2, !r.2.1), (!r.1.2, !r.1.1))

theorem swapY_on (r : Row) :
    X (swapY r) = -X r ∧ Y (swapY r) = -Y r ∧ Z (swapY r) = Z r ∧ W (swapY r) = W r := by
  simp only [swapY, X, Y, Z, W, b_not]
  exact ⟨by ring, by ring, by ring, by ring⟩

theorem swapZ_on (r : Row) :
    X (swapZ r) = -X r ∧ Y (swapZ r) = Y r ∧ Z (swapZ r) = -Z r ∧ W (swapZ r) = W r := by
  simp only [swapZ, X, Y, Z, W, b_not]
  exact ⟨by ring, by ring, by ring, by ring⟩

theorem swapW_on (r : Row) :
    X (swapW r) = -X r ∧ Y (swapW r) = Y r ∧ Z (swapW r) = Z r ∧ W (swapW r) = -W r := by
  simp only [swapW, X, Y, Z, W, b_not]
  exact ⟨by ring, by ring, by ring, by ring⟩

def mono (a c d e : ℕ) (r : Row) := X r ^ a * Y r ^ c * Z r ^ d * W r ^ e

def Local (u : Row → ℝ) := ∃ a c d e : ℕ, u = mono a c d e

theorem local_one : Local (fun _ => 1) := by
  refine ⟨0, 0, 0, 0, ?_⟩
  funext r
  simp [mono]

theorem parities {u : Row → ℝ} (hu : (∑ r, u r) ≠ 0) (f : Row → Row)
    (hf : Function.Involutive f) (a c : ℕ)
    (hs : ∀ r, u (f r) = ((-1:ℝ)^a * (-1:ℝ)^c) * u r) :
    Even a ↔ Even c := by
  let g : Row ≃ Row := ⟨f, f, hf, hf⟩
  have e : ∑ r, u (f r) = ∑ r, u r := g.sum_comp u
  simp_rw [hs] at e
  rw [← Finset.mul_sum] at e
  have h : (-1:ℝ)^a * (-1:ℝ)^c = 1 :=
    mul_right_cancel₀ hu (e.trans (one_mul _).symm)
  constructor
  · intro ha
    rcases Nat.even_or_odd c with hc | hc
    · exact hc
    · exfalso; rw [ha.neg_one_pow, hc.neg_one_pow] at h; norm_num at h
  · intro hc
    rcases Nat.even_or_odd a with ha | ha
    · exact ha
    · exfalso; rw [ha.neg_one_pow, hc.neg_one_pow] at h; norm_num at h

theorem local_pos (u : Row → ℝ) (hu : Local u) : 0 ≤ ∑ r, u r := by
  obtain ⟨a, c, d, e, rfl⟩ := hu
  by_cases hs : (∑ r, mono a c d e r) = 0
  · exact hs.ge
  have hc := parities hs swapY (by intro r; simp [swapY]) a c (by
    intro r
    obtain ⟨h₁,h₂,h₃,h₄⟩ := swapY_on r
    unfold mono
    rw [h₁,h₂,h₃,h₄, neg_eq_neg_one_mul (X r), neg_eq_neg_one_mul (Y r), mul_pow, mul_pow]
    ring)
  have hd := parities hs swapZ (by intro r; simp [swapZ]) a d (by
    intro r
    obtain ⟨h₁,h₂,h₃,h₄⟩ := swapZ_on r
    unfold mono
    rw [h₁,h₂,h₃,h₄, neg_eq_neg_one_mul (X r), neg_eq_neg_one_mul (Z r), mul_pow, mul_pow]
    ring)
  have he := parities hs swapW (by intro r; simp [swapW]) a e (by
    intro r
    obtain ⟨h₁,h₂,h₃,h₄⟩ := swapW_on r
    unfold mono
    rw [h₁,h₂,h₃,h₄, neg_eq_neg_one_mul (X r), neg_eq_neg_one_mul (W r), mul_pow, mul_pow]
    ring)
  apply Finset.sum_nonneg
  intro r _
  by_cases ha : Even a
  · exact mul_nonneg (mul_nonneg (mul_nonneg (ha.pow_nonneg _) ((hc.mp ha).pow_nonneg _))
      ((hd.mp ha).pow_nonneg _)) ((he.mp ha).pow_nonneg _)
  · obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp ha
    obtain ⟨l, hl⟩ := Nat.not_even_iff_odd.mp (mt hc.mpr ha)
    obtain ⟨m, hm⟩ := Nat.not_even_iff_odd.mp (mt hd.mpr ha)
    obtain ⟨n, hn⟩ := Nat.not_even_iff_odd.mp (mt he.mpr ha)
    unfold mono
    rw [hk, hl, hm, hn, pow_succ, pow_succ (Y r), pow_succ (Z r), pow_succ (W r)]
    have heq : X r ^ (2*k) * X r * (Y r ^ (2*l) * Y r) *
        (Z r ^ (2*m) * Z r) * (W r ^ (2*n) * W r) =
        (X r * Y r * Z r * W r) * (X r ^ k * Y r ^ l * Z r ^ m * W r ^ n)^2 := by ring
    rw [heq]
    exact mul_nonneg (rows_nonneg _) (sq_nonneg _)

variable {V : Type} [Fintype V] [DecidableEq V]

theorem localX (v : V) : Acts Local (fun s => X (s v)) := by
  apply Acts.at_site v X
  rintro _ ⟨a,c,d,e,rfl⟩
  refine ⟨a+1,c,d,e,?_⟩
  funext r
  unfold mono
  rw [pow_succ]
  ring

theorem localY (v : V) : Acts Local (fun s => Y (s v)) := by
  apply Acts.at_site v Y
  rintro _ ⟨a,c,d,e,rfl⟩
  refine ⟨a,c+1,d,e,?_⟩
  funext r
  unfold mono
  rw [pow_succ]
  ring

theorem localZ (v : V) : Acts Local (fun s => Z (s v)) := by
  apply Acts.at_site v Z
  rintro _ ⟨a,c,d,e,rfl⟩
  refine ⟨a,c,d+1,e,?_⟩
  funext r
  unfold mono
  rw [pow_succ]
  ring

theorem localW (v : V) : Acts Local (fun s => W (s v)) := by
  apply Acts.at_site v W
  rintro _ ⟨a,c,d,e,rfl⟩
  refine ⟨a,c,d,e+1,?_⟩
  funext r
  unfold mono
  rw [pow_succ, mul_assoc]

end
end LinIsing.UISDC.RealSpin.Four
