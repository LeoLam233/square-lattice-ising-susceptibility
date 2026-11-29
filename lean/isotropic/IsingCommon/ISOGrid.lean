import IsingCommon.ISOArithmetic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.Linarith

/-! Physical angular grid and least resonant order.  Positive and negative signs are both
allowed for odd particle number.  Positive sign is the even-order case.
Source: isotropic-susceptibility.tex, 330–352 and 388–399. -/
namespace LinIsing.ISO

noncomputable section

inductive Phase where
  | high
  | low
  deriving DecidableEq, Repr

inductive Sign where
  | plus
  | minus
  deriving DecidableEq, Repr

def signValue : Sign → ℂ
  | .plus => 1
  | .minus => -1

def physicalOrder (p : Phase) (N : ℕ) : Prop :=
  0 < N ∧ N % 2 = (match p with | .high => 1 | .low => 0)

def admittedSign (p : Phase) (σ : Sign) : Prop := p = .high ∨ σ = .plus

/-- e^(iNq)=σ. The power form uses the same angle for the two canonical grid conditions. -/
def onGrid (σ : Sign) (N : ℕ) (q : ℝ) : Prop :=
  Complex.exp ((q : ℂ) * Complex.I) ^ N = signValue σ

def endpointAngle (x : ℝ) : ℝ := Real.arccos (x - 1)

def boundaryPhase (x q : ℝ) : ℝ := Real.arccos (x - Real.cos q)

/-- Both angular grids and the strict oscillatory interval in equation (7). -/
def isCollision (σ : Sign) (x : ℝ) (N : ℕ) (q : ℝ) : Prop :=
  |q| < endpointAngle x ∧ onGrid σ N q ∧ onGrid σ N (boundaryPhase x q)

def resonantOrder (p : Phase) (σ : Sign) (x : ℝ) (N : ℕ) : Prop :=
  physicalOrder p N ∧ ∃ q : ℝ, isCollision σ x N q

def leastResonantOrder (p : Phase) (σ : Sign) (x : ℝ) (n : ℕ) : Prop :=
  resonantOrder p σ x n ∧ ∀ m, resonantOrder p σ x m → n ≤ m

def admittedGridEnergy (p : Phase) (σ : Sign) (x : ℝ) : Prop :=
  admittedSign p σ ∧ x ≠ 1 ∧
    ∃ (N : ℕ) (α : ℝ), physicalOrder p N ∧ 0 < α ∧ α < Real.pi / 2 ∧
      onGrid σ N α ∧ x = 2 * Real.cos α

theorem onGrid_exp_iff (σ : Sign) (N : ℕ) (q : ℝ) :
    onGrid σ N q ↔ Complex.exp ((N : ℂ) * ((q : ℂ) * Complex.I)) = signValue σ := by
  rw [Complex.exp_nat_mul]
  rfl

theorem diagonal_grid_geometry {α : ℝ} (hα : 0 < α) (hαπ : α < Real.pi / 2) :
    0 < 2 * Real.cos α ∧ 2 * Real.cos α < 2 ∧
    |α| < endpointAngle (2 * Real.cos α) ∧ boundaryPhase (2 * Real.cos α) α = α := by
  have hπ := Real.pi_pos
  have haπ : α ≤ Real.pi := by linarith
  have hcospos : 0 < Real.cos α :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, hαπ⟩
  have hcoslt : Real.cos α < 1 := by
    simpa using Real.cos_lt_cos_of_nonneg_of_le_pi (x := 0) (by rfl) haπ hα
  have ha := Real.arccos_cos hα.le haπ
  have hb := Real.arccos_lt_arccos
    (x := 2 * Real.cos α - 1) (y := Real.cos α) (by linarith) (by linarith) hcoslt.le
  rw [ha] at hb
  refine ⟨by linarith, by linarith, ?_, ?_⟩
  · simpa [endpointAngle, abs_of_pos hα] using hb
  · unfold boundaryPhase
    rwa [show 2 * Real.cos α - Real.cos α = Real.cos α by ring]

theorem diagonal_is_collision {σ : Sign} {N : ℕ} {α : ℝ} (hα : 0 < α)
    (hαπ : α < Real.pi / 2) (hgrid : onGrid σ N α) :
    isCollision σ (2 * Real.cos α) N α := by
  obtain ⟨_, _, hangle, hphase⟩ := diagonal_grid_geometry hα hαπ
  exact ⟨hangle, hgrid, by rwa [hphase]⟩

theorem admitted_energy_interval {p : Phase} {σ : Sign} {x : ℝ}
    (hx : admittedGridEnergy p σ x) : 0 < x ∧ x < 2 := by
  obtain ⟨_, _, _, α, _, ha, hb, _, rfl⟩ := hx
  obtain ⟨h0, h2, _⟩ := diagonal_grid_geometry ha hb
  exact ⟨h0, h2⟩

/-- The minimum ranges over *all* collisions at x. The diagonal tuple witnesses
nonemptiness, without any assertion that it realizes the minimum. -/
theorem admitted_grid_has_least_order {p : Phase} {σ : Sign} {x : ℝ}
    (hx : admittedGridEnergy p σ x) : ∃ n, leastResonantOrder p σ x n := by
  obtain ⟨_, _, N, α, hN, ha, hb, hag, rfl⟩ := hx
  exact exists_least_of_hit ⟨N, hN, α, diagonal_is_collision ha hb hag⟩

theorem least_order_unique {p : Phase} {σ : Sign} {x : ℝ} {n m : ℕ}
    (hn : leastResonantOrder p σ x n) (hm : leastResonantOrder p σ x m) : n = m :=
  le_antisymm (hn.2 m hm.1) (hm.2 n hn.1)

theorem smaller_orders_nonresonant {p : Phase} {σ : Sign} {x : ℝ} {n m : ℕ}
    (hn : leastResonantOrder p σ x n) (hm : m < n) : ¬ resonantOrder p σ x m :=
  fun hr => (Nat.not_le_of_lt hm) (hn.2 m hr)

theorem interior_phase {x q : ℝ} (hx₀ : 0 < x) (hx₂ : x < 2)
    (hq : |q| < endpointAngle x) :
    0 < boundaryPhase x q ∧ boundaryPhase x q < Real.pi ∧
      Real.cos (boundaryPhase x q) = x - Real.cos q := by
  have hbc := Real.cos_arccos (x := x - 1) (by linarith) (by linarith)
  have hb := Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg q)
    (Real.arccos_le_pi (x - 1)) hq
  rw [hbc, Real.cos_abs] at hb
  have hlo : -1 < x - Real.cos q := by linarith [Real.cos_le_one q]
  have hhi : x - Real.cos q < 1 := by linarith
  exact ⟨Real.arccos_pos.mpr hhi, Real.arccos_lt_pi.mpr hlo,
    Real.cos_arccos hlo.le hhi.le⟩

theorem collision_order_one_impossible {σ : Sign} {x q : ℝ} (hx₀ : 0 < x) (hx₂ : x < 2)
    (hc : isCollision σ x 1 q) : False := by
  obtain ⟨hψ₀, hψπ, _⟩ := interior_phase hx₀ hx₂ hc.1
  have hsin := Real.sin_pos_of_pos_of_lt_pi hψ₀ hψπ
  have hs := congrArg Complex.im hc.2.2
  cases σ <;> simp [signValue, Complex.exp_mul_I] at hs <;>
    exact (ne_of_gt hsin) hs

theorem least_order_at_least_two {p : Phase} {σ : Sign} {x : ℝ} {n : ℕ}
    (hx : admittedGridEnergy p σ x) (hn : leastResonantOrder p σ x n) : 2 ≤ n := by
  have hp := hn.1.1.1
  obtain ⟨h0, h2⟩ := admitted_energy_interval hx
  by_contra! h
  have hn1 : n = 1 := by omega
  obtain ⟨q, hq⟩ := hn.1.2
  exact collision_order_one_impossible h0 h2 (hn1 ▸ hq)

end
end LinIsing.ISO
