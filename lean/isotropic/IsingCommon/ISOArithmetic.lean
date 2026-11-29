import Init

/-! Arithmetic at a general first resonant order, for every integer order at least two.
The signed exponent is the degree of the radial density after a pole of order m.
Source: isotropic-susceptibility.tex, lines 376–384, 398–399, 444–469. -/
namespace LinIsing.ISO

def criticalOrder (n : Nat) : Nat := (n * n - 2) / 2

def radialExponent (n m : Nat) : Int :=
  ((n * n : Nat) : Int) - 2 - 2 * (m : Int)

def pairCount : Nat → Nat
  | 0 => 0
  | n + 1 => pairCount n + n

theorem twice_pairCount_add (n : Nat) : 2 * pairCount n + n = n * n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [pairCount, Nat.succ_mul, Nat.mul_succ]
    omega

theorem square_ge_four {n : Nat} (hn : 2 ≤ n) : 4 ≤ n * n :=
  Nat.mul_le_mul hn hn

theorem criticalOrder_odd {n : Nat} (hn : 2 ≤ n) (hodd : n % 2 = 1) :
    2 * criticalOrder n + 3 = n * n := by
  have hsq := square_ge_four hn
  have hmod : (n * n) % 2 = 1 := by rw [Nat.mul_mod, hodd]
  unfold criticalOrder
  omega

theorem criticalOrder_even {n : Nat} (hn : 2 ≤ n) (heven : n % 2 = 0) :
    2 * criticalOrder n + 2 = n * n := by
  have hsq := square_ge_four hn
  have hmod : (n * n) % 2 = 0 := by rw [Nat.mul_mod, heven]
  unfold criticalOrder
  omega

/-- Integer characterization of the ceiling k = ceil((n²−3)/2) without rounding in ℝ. -/
theorem criticalOrder_le_iff {n j : Nat} (hn : 2 ≤ n) :
    criticalOrder n ≤ j ↔ n * n ≤ 2 * j + 3 := by
  have hsq := square_ge_four hn
  unfold criticalOrder
  omega

theorem first_order_is_in_finite_head {n : Nat} (hn : 2 ≤ n) :
    n ≤ 2 * criticalOrder n + 4 := by
  have hmul : n ≤ n * n := by
    have h := Nat.mul_le_mul_left n (show 1 ≤ n by omega)
    simpa using h
  have h := (criticalOrder_le_iff (j := criticalOrder n) hn).1 (Nat.le_refl _)
  omega

theorem odd_critical_radialExponent {n : Nat} (hn : 2 ≤ n) (hodd : n % 2 = 1) :
    radialExponent n (criticalOrder n + 1) = -1 := by
  have h := criticalOrder_odd hn hodd
  unfold radialExponent
  omega

theorem even_critical_radialExponent {n : Nat} (hn : 2 ≤ n) (heven : n % 2 = 0) :
    radialExponent n (criticalOrder n + 1) = -2 := by
  have h := criticalOrder_even hn heven
  unfold radialExponent
  omega

theorem lower_poles_integrable_exponent {n m : Nat} (hn : 2 ≤ n)
    (hm : m ≤ criticalOrder n) : -1 < radialExponent n m := by
  have hsq := square_ge_four hn
  unfold radialExponent
  unfold criticalOrder at hm
  omega

theorem higher_orders_integrable_exponent {n N : Nat} (hn : 2 ≤ n) (hN : n < N) :
    -1 < radialExponent N (criticalOrder n + 1) := by
  have hp : (n + 1) * (n + 1) ≤ N * N := Nat.mul_le_mul hN hN
  simp only [Nat.succ_mul, Nat.mul_succ] at hp
  have hsq := square_ge_four hn
  unfold criticalOrder radialExponent
  omega

/-- An unbounded choice of particle numbers forces unbounded critical derivative orders.
The exclusion of finitely many energies of bounded particle number is a separate geometric step. -/
theorem criticalOrder_exceeds {r n : Nat} (hn : 2 * r + 4 ≤ n) : r < criticalOrder n := by
  have htwo : 2 ≤ n := by omega
  have hmul : 2 * n ≤ n * n := Nat.mul_le_mul_right n htwo
  by_cases h : criticalOrder n ≤ r
  · have hsq := (criticalOrder_le_iff htwo).1 h
    omega
  · omega

/-- The order is minimized over any genuine collision, including nondiagonal ones. -/
theorem exists_least_of_hit {p : Nat → Prop} (h : ∃ n, p n) :
    ∃ n, p n ∧ ∀ m, p m → n ≤ m := by
  obtain ⟨n, hn⟩ := h
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hs : ∃ m, m < n ∧ p m
    · obtain ⟨m, hm, hpm⟩ := hs
      exact ih m hm hpm
    · exact ⟨n, hn, fun m hpm => Nat.le_of_not_lt (fun hm => hs ⟨m, hm, hpm⟩)⟩

end LinIsing.ISO
