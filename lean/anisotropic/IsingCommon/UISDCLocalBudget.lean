import Std.Tactic

/-!
Integer indices in the constrained Gaussian and transfer estimates of
Lin, anisotropic-susceptibility-boundary-jets.tex, lines 1838–1845,
1951–1954, 1992–2001, 2930–2952 and 3038–3048.  Doubled degrees keep
the even and odd cases exact before passing to real exponents.
-/

namespace IsingManuscript.UISDC

/-- Twice the radial shape exponent on the plane of fixed total momentum,
with a squared Vandermonde retained on the first `l` labels. -/
def twiceShapeExponent (N l : Nat) : Nat :=
  N - 1 + l * (l - 1)

/-- The greatest order permitted by the strict tail budget, for `n ≥ 2`. -/
def highestTailDerivative (n : Nat) : Nat :=
  (n ^ 2 - 4) / 2

/-- The order of the first singular radial derivative in a resonant chart. -/
def radialDerivativeOrder (n : Nat) : Nat :=
  (n ^ 2 - 1) / 2

theorem fullBlock_shapeExponent (n : Nat) (hn : 1 ≤ n) :
    twiceShapeExponent n n = n ^ 2 - 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  simp [twiceShapeExponent, Nat.pow_succ, Nat.add_mul, Nat.mul_add]
  omega

theorem shapeExponent_retained_monotone {N n : Nat} (hn : 2 ≤ n) (hN : n ≤ N) :
    twiceShapeExponent N n = (n ^ 2 - 1) + (N - n) := by
  have h := fullBlock_shapeExponent n (by omega)
  unfold twiceShapeExponent at *
  omega

theorem highestTailDerivative_spec {n j : Nat} (hn : 2 ≤ n) :
    2 * j < n ^ 2 - 3 ↔ j ≤ highestTailDerivative n := by
  have h := Nat.pow_le_pow_left hn 2
  change 4 ≤ n ^ 2 at h
  unfold highestTailDerivative
  omega

private theorem square_mod_two (n : Nat) : n ^ 2 % 2 = n % 2 := by
  rw [Nat.pow_mod]
  have h := Nat.mod_lt n (by decide : 0 < 2)
  rcases (show n % 2 = 0 ∨ n % 2 = 1 by omega) with h | h <;> rw [h] <;> decide

/-- At the largest admissible order, the shell exponent is `−3/2`
for an even first particle number and `−2` for an odd one. -/
theorem sharpTail_exponent_gap {n : Nat} (hn : 2 ≤ n) :
    twiceShapeExponent n n - 2 * highestTailDerivative n =
      3 + n % 2 := by
  rw [fullBlock_shapeExponent n (by omega)]
  have h := Nat.pow_le_pow_left hn 2
  change 4 ≤ n ^ 2 at h
  have hp := square_mod_two n
  unfold highestTailDerivative
  omega

/-- In A.4 the two values of `2ν = 2(k+1) − 2a` are 1 (even) and 2 (odd). -/
theorem localPeriod_singular_order_gap {n : Nat} (hn : 2 ≤ n) :
    2 * (radialDerivativeOrder n + 1) - twiceShapeExponent n n =
      1 + n % 2 := by
  rw [fullBlock_shapeExponent n (by omega)]
  have h := Nat.pow_le_pow_left hn 2
  change 4 ≤ n ^ 2 at h
  have hp := square_mod_two n
  unfold radialDerivativeOrder
  omega

/-- The leading radial chart becomes singular one order after the last
continuous derivative in LT, and two orders after it in HT. -/
theorem radialOrder_eq_highestTail_add {n : Nat} (hn : 2 ≤ n) :
    radialDerivativeOrder n = highestTailDerivative n + 1 + n % 2 := by
  have h := Nat.pow_le_pow_left hn 2
  change 4 ≤ n ^ 2 at h
  have hp := square_mod_two n
  unfold highestTailDerivative radialDerivativeOrder
  omega

/-- The higher parity tail, starting at `n+2`, admits the singular
derivative order `k` of the first coefficient (lines 1951–1954). -/
theorem radialOrder_admissible_in_higher_tail {n : Nat} (hn : 2 ≤ n) :
    2 * radialDerivativeOrder n < (n + 2) ^ 2 - 3 := by
  have h := Nat.pow_le_pow_left hn 2
  change 4 ≤ n ^ 2 at h
  unfold radialDerivativeOrder
  simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.add_mul, Nat.mul_add] at *
  omega

/-- Odd particle numbers resonant with a fixed positive odd denominator
are precisely its odd multiples. The parametrization retains the same
particle index when comparing adjacent models (lines 2124, 2568–2574). -/
theorem odd_resonant_indices {n p : Nat} (hp : p % 2 = 1) :
    p ∣ n ∧ n % 2 = 1 ↔ ∃ m : Nat, n = p * (2 * m + 1) := by
  constructor
  · rintro ⟨⟨l, rfl⟩, hl⟩
    rw [Nat.mul_mod, hp, Nat.one_mul, Nat.mod_mod] at hl
    exact ⟨l / 2, congrArg (p * ·) (by omega)⟩
  · rintro ⟨m, rfl⟩
    refine ⟨⟨_, rfl⟩, ?_⟩
    rw [Nat.mul_mod, hp, Nat.one_mul, Nat.mod_mod]
    omega

theorem adjacent_resonant_index_step (m p : Nat) :
    p * (2 * (m + 1) + 1) = p * (2 * m + 1) + 2 * p := by
  simp only [Nat.mul_add, Nat.mul_one]
  omega

end IsingManuscript.UISDC
