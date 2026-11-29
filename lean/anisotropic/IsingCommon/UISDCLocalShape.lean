import Std.Tactic

/-!
Algebra on the actual lists of angular coordinates in the manuscript.
In particular all pair formulas extend to diagonals: none of their
proofs divides by a coordinate difference. These identities apply in
any commutative ring, hence both to real shape coordinates and to the
complex polynomials of the collision chart.
-/

namespace IsingManuscript.UISDC.Shape

open Lean.Grind
attribute [local instance] Semiring.natCast

variable {R : Type u} [CommRing R]

def powerSum (k : Nat) (xs : List R) : R := (xs.map (· ^ k)).sum

def pairSum (f : R → R → R) : List R → R
  | [] => 0
  | x :: xs => (xs.map (f x)).sum + pairSum f xs

def pairProduct (f : R → R → R) : List R → R
  | [] => 1
  | x :: xs => (xs.map (f x)).prod * pairProduct f xs

/-- Product of squared differences, one factor for each unordered
pair of labels, including pairs whose coordinate values coincide. -/
def vandermondeSq (xs : List R) : R :=
  pairProduct (fun x y => (x - y)^2) xs

theorem sum_append_last (xs : List R) (t : R) :
    (xs ++ [t]).sum = xs.sum + t := by
  induction xs with
  | nil => simp; grind
  | cons x xs ih => simp only [List.cons_append, List.sum_cons, ih]; grind

/-- Restore the dependent last coordinate, using the independent
coordinates exactly in the order of the `dx′` measure in A.2. -/
def affineCoordinates (s : R) (xs : List R) : List R :=
  xs ++ [s - xs.sum]

theorem affineCoordinates_total (s : R) (xs : List R) :
    (affineCoordinates s xs).sum = s := by
  rw [affineCoordinates, sum_append_last]
  grind

theorem sum_translate (xs : List R) (a : R) :
    (xs.map (fun x => x + a)).sum = xs.sum + (xs.length : R) * a := by
  induction xs with
  | nil => simp [Semiring.natCast_zero]; grind
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Semiring.natCast_succ, ih]
    grind

theorem quadratic_translate (xs : List R) (a : R) :
    powerSum 2 (xs.map (fun x => x + a)) =
      powerSum 2 xs + 2 * a * xs.sum + (xs.length : R) * a^2 := by
  induction xs with
  | nil => simp [powerSum, Semiring.natCast_zero]; grind
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Semiring.natCast_succ,
      powerSum] at *
    grind

theorem quadratic_translate_centered (xs : List R) (h : xs.sum = 0) (a : R) :
    powerSum 2 (xs.map (fun x => x + a)) = powerSum 2 xs + (xs.length : R) * a^2 := by
  rw [quadratic_translate, h]
  grind

private theorem translatedRow (x a : R) (xs : List R) :
    ((xs.map (fun y => y + a)).map (fun y => (x + a - y)^2)).prod =
      (xs.map (fun y => (x-y)^2)).prod := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    simp only [List.map_cons, List.prod_cons, ih]
    grind

/-- Translation invariance used both for `H_s` and for a fixed winding. -/
theorem vandermondeSq_translate (xs : List R) (a : R) :
    vandermondeSq (xs.map (fun x => x + a)) = vandermondeSq xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change ((xs.map (fun y => y + a)).map (fun y => (x+a-y)^2)).prod *
      vandermondeSq (xs.map (fun y => y+a)) =
      (xs.map (fun y => (x-y)^2)).prod * vandermondeSq xs
    rw [translatedRow, ih]

private theorem row_mixed (x : R) (xs : List R) :
    (xs.map (fun y => x^2 + x*y + y^2)).sum =
      (xs.length : R)*x^2 + x*xs.sum + powerSum 2 xs := by
  induction xs with
  | nil => simp [powerSum, Semiring.natCast_zero]; grind
  | cons y ys ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Semiring.natCast_succ,
      powerSum] at *
    grind

private theorem row_squareDifferences (x : R) (xs : List R) :
    (xs.map (fun y => (x-y)^2)).sum =
      (xs.length : R)*x^2 - 2*x*xs.sum + powerSum 2 xs := by
  induction xs with
  | nil => simp [powerSum, Semiring.natCast_zero]; grind
  | cons y ys ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Semiring.natCast_succ,
      powerSum] at *
    grind

/-- The algebraic contribution of the squared Vandermonde to the
tangential divergence, manuscript lines 2426–2428, with the off-plane
correction exhibited explicitly. -/
theorem mixedPair_identity (xs : List R) :
    2 * pairSum (fun x y => x^2 + x*y + y^2) xs =
      (2*(xs.length : R)-3) * powerSum 2 xs + xs.sum^2 := by
  induction xs with
  | nil => simp [pairSum, powerSum, Semiring.natCast_zero]; grind
  | cons x xs ih =>
    simp only [pairSum, row_mixed, List.length_cons, Semiring.natCast_succ,
      List.sum_cons, powerSum, List.map_cons] at *
    grind

/-- The rough density estimate at the negative edge uses this identity
at line 2280 and then the nonnegativity of the squared total momentum. -/
theorem pair_squareDifferences (xs : List R) :
    pairSum (fun x y => (x-y)^2) xs =
      (xs.length : R) * powerSum 2 xs - xs.sum^2 := by
  induction xs with
  | nil => simp [pairSum, powerSum, Semiring.natCast_zero]; grind
  | cons x xs ih =>
    simp only [pairSum, row_squareDifferences, List.length_cons, Semiring.natCast_succ,
      List.sum_cons, powerSum, List.map_cons] at *
    grind

/-- The centered field's sphere flux `x·V=P₄(x)` (line 2421). -/
theorem quarticFlux (xs : List R) (a : R) :
    (xs.map (fun x => x*(x^3-a))).sum = powerSum 4 xs - a*xs.sum := by
  induction xs with
  | nil => simp [powerSum]; grind
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, powerSum] at *
    grind

end IsingManuscript.UISDC.Shape
