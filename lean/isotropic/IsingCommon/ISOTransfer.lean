import IsingCommon.ISOGrid
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! The quadratic dispersion equation, its unique open-disk root, and the
upper-side branch in an interior collision. Source: 108–121, 239–245, 350–367. -/
namespace LinIsing.ISO

noncomputable section

def solvesDispersion (W u : ℂ) : Prop := u ^ 2 - 2 * W * u + 1 = 0

def offSegment (W : ℂ) : Prop := W.im ≠ 0 ∨ 1 < |W.re|

def quadraticRoot (W : ℂ) : ℂ := W + (W ^ 2 - 1) ^ (2⁻¹ : ℂ)

/-- On the complement of [-1,1], this is the unique root in the open disk. -/
def diskRoot (W : ℂ) : ℂ :=
  if ‖quadraticRoot W‖ < 1 then quadraticRoot W else (quadraticRoot W)⁻¹

/-- This is the analytic continuation of the upper physical root near each
oscillatory W=cos ψ, 0<ψ<π. The sign at a collision is part of the computation. -/
def upperRoot (W : ℂ) : ℂ := W - Complex.I * (1 - W ^ 2) ^ (2⁻¹ : ℂ)

theorem quadraticRoot_solves (W : ℂ) : solvesDispersion W (quadraticRoot W) := by
  have h := Complex.cpow_nat_inv_pow (W ^ 2 - 1) (n := 2) (by decide)
  unfold solvesDispersion quadraticRoot
  linear_combination h

theorem upperRoot_solves (W : ℂ) : solvesDispersion W (upperRoot W) := by
  have h := Complex.cpow_nat_inv_pow (1 - W ^ 2) (n := 2) (by decide)
  simp only [Nat.cast_ofNat] at h
  unfold solvesDispersion upperRoot
  calc
    _ = -(1 - W ^ 2) + Complex.I ^ 2 * ((1 - W ^ 2) ^ (2⁻¹ : ℂ)) ^ 2 + 2 * (1 - W ^ 2) := by ring
    _ = 0 := by rw [Complex.I_sq, h]; ring

theorem dispersion_ne_zero {W u : ℂ} (h : solvesDispersion W u) : u ≠ 0 := by
  rintro rfl
  simp [solvesDispersion] at h

theorem dispersion_sum {W u : ℂ} (h : solvesDispersion W u) : u + u⁻¹ = 2 * W := by
  have hu := dispersion_ne_zero h
  unfold solvesDispersion at h
  field_simp [hu]
  linear_combination h

theorem dispersion_of_sum {W u : ℂ} (hu : u ≠ 0) (h : u + u⁻¹ = 2 * W) :
    solvesDispersion W u := by
  unfold solvesDispersion
  rw [← h]
  field_simp
  ring

theorem dispersion_inverse {W u : ℂ} (h : solvesDispersion W u) : solvesDispersion W u⁻¹ := by
  apply dispersion_of_sum (inv_ne_zero (dispersion_ne_zero h))
  simpa [add_comm] using dispersion_sum h

theorem dispersion_roots {W u v : ℂ} (hu : solvesDispersion W u) (hv : solvesDispersion W v) :
    v = u ∨ v = u⁻¹ := by
  have h : (v - u) * (v - u⁻¹) = 0 := calc
    _ = v ^ 2 - (u + u⁻¹) * v + u * u⁻¹ := by ring
    _ = 0 := by rw [dispersion_sum hu, mul_inv_cancel₀ (dispersion_ne_zero hu)]; exact hv
  exact (mul_eq_zero.mp h).imp sub_eq_zero.mp sub_eq_zero.mp

theorem offSegment_root_not_unit {W u : ℂ} (hW : offSegment W) (hu : solvesDispersion W u) :
    ‖u‖ ≠ 1 := by
  intro hnorm
  have hn : Complex.normSq u = 1 := by rw [Complex.normSq_eq_norm_sq, hnorm]; norm_num
  have hinv : u⁻¹ = (star u) := by simp [Complex.inv_def, hn]
  have he := dispersion_sum hu
  rw [hinv] at he
  change u + (starRingEnd ℂ) u = 2 * W at he
  rw [Complex.add_conj] at he
  have hwim := congrArg Complex.im he
  have hwre := congrArg Complex.re he
  simp at hwim hwre
  rcases hW with him | hre
  · exact him (by linarith)
  · have h := Complex.abs_re_le_norm u
    rw [hnorm] at h
    have hwe : W.re = u.re := by linarith
    rw [hwe] at hre
    linarith

theorem diskRoot_spec {W : ℂ} (hW : offSegment W) :
    solvesDispersion W (diskRoot W) ∧ ‖diskRoot W‖ < 1 := by
  have hr := quadraticRoot_solves W
  have hne := offSegment_root_not_unit hW hr
  unfold diskRoot
  split_ifs with h
  · exact ⟨hr, h⟩
  · have hgt : 1 < ‖quadraticRoot W‖ := lt_of_le_of_ne (le_of_not_gt h) (Ne.symm hne)
    exact ⟨dispersion_inverse hr, by simpa using inv_lt_one_of_one_lt₀ hgt⟩

theorem diskRoot_unique {W u : ℂ} (hW : offSegment W) (hu : solvesDispersion W u)
    (hn : ‖u‖ < 1) : diskRoot W = u := by
  obtain ⟨hd, hdlt⟩ := diskRoot_spec hW
  rcases dispersion_roots hd hu with h | h
  · exact h.symm
  · rw [h, norm_inv] at hn
    have hp : 0 < ‖diskRoot W‖ := norm_pos_iff.mpr (dispersion_ne_zero hd)
    have hgt := (one_lt_inv₀ hp).mpr hdlt
    linarith

theorem energy_angle_offSegment {E : ℂ} (hE : E.im ≠ 0 ∨ 2 < |E.re|) (q : ℝ) :
    offSegment (E - (Real.cos q : ℂ)) := by
  rcases hE with him | hre
  · exact Or.inl (by simpa using him)
  · right
    simp only [Complex.sub_re, Complex.ofReal_re]
    rcases lt_abs.mp hre with h | h
    · exact lt_abs.mpr (Or.inl (by linarith [Real.cos_le_one q]))
    · exact lt_abs.mpr (Or.inr (by linarith [Real.neg_one_le_cos q]))

/-- The continued sheet at the collision is cos ψ−i sin ψ, equivalently exp(−iψ).
The sign follows from the positive real square root. -/
theorem upperRoot_at_angle {ψ : ℝ} (hψ₀ : 0 < ψ) (hψπ : ψ < Real.pi) :
    upperRoot (Real.cos ψ : ℂ) = (Real.cos ψ : ℂ) - Complex.I * (Real.sin ψ : ℂ) := by
  have hpos := Real.sin_pos_of_pos_of_lt_pi hψ₀ hψπ
  have htrig : (1 : ℂ) - (Real.cos ψ : ℂ)^2 = (Real.sin ψ : ℂ)^2 := by
    exact_mod_cast (show 1 - Real.cos ψ ^ 2 = Real.sin ψ ^ 2 by linarith [Real.sin_sq_add_cos_sq ψ])
  unfold upperRoot
  rw [htrig, Complex.sq_cpow_two_inv (x := (Real.sin ψ : ℂ)) (by exact hpos)]

theorem upperRoot_at_angle_exp {ψ : ℝ} (hψ₀ : 0 < ψ) (hψπ : ψ < Real.pi) :
    upperRoot (Real.cos ψ : ℂ) = Complex.exp (-((ψ : ℂ) * Complex.I)) := by
  rw [upperRoot_at_angle hψ₀ hψπ, ← neg_mul, Complex.exp_mul_I]
  simp only [Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  ring

end
end LinIsing.ISO
