import IsingCommon.UISDCSpectrumTaylor

open Filter Set
open scoped Topology

namespace LinIsing.UISDC.SpectralDisplacement

theorem adjacent_value_strict {n : ℕ} (hn : 1 < n) :
    |-Real.cos (Real.pi / (n : ℝ))| < 1 := by
  have hnr : (1 : ℝ) < n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have h₀ : 0 < Real.pi / (n : ℝ) := div_pos Real.pi_pos hn0
  have hπ : Real.pi / (n : ℝ) < Real.pi := by
    rw [div_lt_iff₀ hn0]
    simpa using (mul_lt_mul_of_pos_left hnr Real.pi_pos)
  have h₁ := Real.cos_lt_cos_of_nonneg_of_le_pi (le_refl (0 : ℝ)) hπ.le h₀
  have h₂ := Real.cos_lt_cos_of_nonneg_of_le_pi h₀.le (le_refl Real.pi) hπ
  rw [Real.cos_zero] at h₁
  rw [Real.cos_pi] at h₂
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

theorem adjacent_value_tendsto :
    Tendsto (fun n : ℕ => (- Real.cos (Real.pi / (n : ℝ)) : ℝ)) atTop (𝓝 (-1)) := by
  simpa using (Real.continuous_cos.continuousAt.tendsto.comp
    (tendsto_const_div_atTop_nhds_zero_nat Real.pi)).neg

/-- The original odd-volume index has value (n-1)/2 and lies in Fin n. -/
theorem odd_adjacent_index {n : ℕ} (hn : Odd n) :
    ∃ j : Fin n, 2 * j.val + 1 = n ∧
      Real.cos (2 * Real.pi * (j.val : ℝ) / n) = -Real.cos (Real.pi / n) := by
  rcases hn with ⟨m, hm⟩
  have hmn : 2 * m + 1 = n := by omega
  have hpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hcast : 2 * (m : ℝ) + 1 = n := by exact_mod_cast hmn
  refine ⟨⟨m, by omega⟩, hmn, ?_⟩
  change Real.cos (2 * Real.pi * (m : ℝ) / n) = _
  rw [← Real.cos_pi_sub]
  congr 1
  field_simp [ne_of_gt hpos]
  linarith only [hcast]

/-- A rational grid value is represented in Fin n at every multiple of q. -/
theorem rational_index_at_multiple {k q n : ℕ} (hk : k < q) (hn : 0 < n) (hqn : q ∣ n) :
    ∃ j : Fin n, Real.cos (2 * Real.pi * (j.val : ℝ) / n) =
      Real.cos (2 * Real.pi * (k : ℝ) / q) := by
  rcases hqn with ⟨m, rfl⟩
  have hm : 0 < m := by
    by_contra! h
    have : m = 0 := by omega
    simp [this] at hn
  have hq : 0 < q := by omega
  refine ⟨⟨k * m, Nat.mul_lt_mul_of_pos_right hk hm⟩, ?_⟩
  change Real.cos (2 * Real.pi * ((k * m : ℕ) : ℝ) / ((q * m : ℕ) : ℝ)) = _
  have hmr : (m : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt hm
  have hqr : (q : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt hq
  congr 1
  push_cast
  field_simp [hmr, hqr]

end LinIsing.UISDC.SpectralDisplacement
