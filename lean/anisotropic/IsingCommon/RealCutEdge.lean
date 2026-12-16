import IsingCommon.RealPressure

/-! A single ferromagnetic edge can be removed before pinning the exterior.
Cross multiplication avoids passing a division through the thermodynamic
limits. -/
namespace LinIsing.UISDC.RealSpin.Two
noncomputable section
open Replica BoundaryJets.Physical Graph
open scoped BigOperators

variable {V : Type} [Fintype V] [DecidableEq V]

def alpha (J : ℝ) := (Real.exp J + Real.exp (-J))/2
def beta (J : ℝ) := (Real.exp J - Real.exp (-J))/2

theorem alpha_gt (J : ℝ) : beta J < alpha J := by
  unfold alpha beta
  linarith [Real.exp_pos (-J)]

theorem beta_pos {J : ℝ} (h : 0 < J) : 0 < beta J :=
  half_pos (sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith)))

def cut (H E : Obs V) (J : ℝ) (σ : V → Bool) := H σ - J * E σ

omit [Fintype V] [DecidableEq V] in
theorem cut_exp (H E : Obs V) (J : ℝ) (he : ∀ σ, E σ = 1 ∨ E σ = -1) (σ : V → Bool) :
    Real.exp (cut H E J σ) = Real.exp (H σ) * (alpha J - beta J * E σ) := by
  unfold cut alpha beta
  rw [sub_eq_add_neg, Real.exp_add]
  rcases he σ with h|h <;> rw [h] <;> simp <;> ring

theorem cut_numerator (H E A : Obs V) (J : ℝ) (he : ∀ σ, E σ = 1 ∨ E σ = -1) :
    numerator (cut H E J) A =
      alpha J * numerator H A - beta J * numerator H (fun σ => A σ * E σ) := by
  unfold numerator
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro σ _
  rw [cut_exp H E J he]
  ring

theorem tilt_cut (H E A : Obs V) (S : Finset V) (J : ℝ)
    (he : ∀ σ, E σ = 1 ∨ E σ = -1) :
    tilted (cut H E J) (pin S) A =
      (alpha J * tilted H (pin S) A - beta J * tilted H (pin S) (fun σ => A σ * E σ)) /
      (alpha J - beta J * tilted H (pin S) E) := by
  simp only [tilted_eq]
  rw [cut_numerator _ _ _ J he, cut_numerator _ _ _ J he]
  have h₁ : (fun σ => A σ * pin S σ * E σ) = fun σ => A σ * E σ * pin S σ := by
    funext σ; ring
  have h₂ : (fun σ => pin S σ * E σ) = fun σ => E σ * pin S σ := by funext σ; ring
  rw [h₁,h₂]
  have hd := (numerator_pin_pos H S).ne'
  rw [← mul_div_assoc, ← mul_div_assoc, ← sub_div, ← mul_div_assoc,
    sub_div' hd, div_div_div_cancel_right₀ hd]

theorem cut_den_pos (H E : Obs V) (S : Finset V) (J : ℝ) (he : ∀ σ, E σ = 1 ∨ E σ = -1) :
    0 < alpha J - beta J * tilted H (pin S) E := by
  have h := div_pos (numerator_pin_pos (cut H E J) S) (numerator_pin_pos H S)
  rw [cut_numerator _ _ _ J he] at h
  have h₂ : (fun σ => pin S σ * E σ) = fun σ => E σ * pin S σ := by funext σ; ring
  rw [h₂, sub_div, mul_div_cancel_right₀ _ (numerator_pin_pos H S).ne', mul_div_assoc] at h
  rw [tilted_eq]
  exact h

theorem cut_comparison (H E A : Obs V) (S : Finset V) (J : ℝ)
    (he : ∀ σ, E σ = 1 ∨ E σ = -1) (hc : Positive (cut H E J)) (ha : Positive A) :
    (alpha J * avg H A - beta J * avg H (fun σ => A σ * E σ)) *
      (alpha J - beta J * tilted H (pin S) E) ≤
    (alpha J * tilted H (pin S) A - beta J * tilted H (pin S) (fun σ => A σ * E σ)) *
      (alpha J - beta J * avg H E) := by
  have h := avg_pin_le hc ha S
  rw [← tilt_empty _ A, tilt_cut _ _ _ _ _ he, tilt_cut _ _ _ _ _ he,
    div_le_div_iff₀ (cut_den_pos _ _ _ _ he) (cut_den_pos _ _ _ _ he)] at h
  simpa only [tilt_empty] using h

theorem cut_equality {a b c e J : ℝ} (hJ : 0 < J) (he : e ≤ 1) (hab : a ≤ b)
    (hc : (alpha J * c - beta J * a) * (alpha J - beta J * e) ≤
      (alpha J * c - beta J * b) * (alpha J - beta J * e)) : a = b := by
  have hd : 0 < alpha J - beta J * e :=
    sub_pos.mpr ((mul_le_of_le_one_right (beta_pos hJ).le he).trans_lt (alpha_gt J))
  have g := le_of_mul_le_mul_right hc hd
  exact le_antisymm hab (le_of_mul_le_mul_left (by linarith only [g]) (beta_pos hJ))

end
end LinIsing.UISDC.RealSpin.Two
