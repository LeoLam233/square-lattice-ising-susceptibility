import IsingCommon.ISOGrid
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Exact scalar annulus periods in the lower bound at the first resonance,
lines 453–463. Angular mass and the localized physical lower bound are separate
steps. No prime or diagonal restriction appears in the period calculation. -/
namespace LinIsing.ISO

noncomputable section
open Filter MeasureTheory Set
open scoped Topology Interval

def criticalAnnulus (n : ℕ) (δ t : ℝ) : ℝ :=
  ∫ r in Real.sqrt t..δ, r ^ radialExponent n (criticalOrder n + 1)

theorem odd_annulus_value {n : ℕ} (hn : 2 ≤ n) (ho : n % 2 = 1)
    {δ t : ℝ} (hδ : 0 < δ) (ht : 0 < t) :
    criticalAnnulus n δ t = Real.log (δ / Real.sqrt t) := by
  rw [criticalAnnulus, odd_critical_radialExponent hn ho]
  simpa using (integral_inv_of_pos (Real.sqrt_pos.mpr ht) hδ)

theorem even_annulus_value {n : ℕ} (hn : 2 ≤ n) (he : n % 2 = 0)
    {δ t : ℝ} (hδ : 0 < δ) (ht : 0 < t) :
    criticalAnnulus n δ t = (Real.sqrt t)⁻¹ - δ⁻¹ := by
  rw [criticalAnnulus, even_critical_radialExponent hn he]
  rw [integral_zpow (Or.inr ⟨by decide, notMem_uIcc_of_lt (Real.sqrt_pos.mpr ht) hδ⟩)]
  norm_num
  ring

theorem sqrt_tendsto_positive_zero :
    Tendsto Real.sqrt (𝓝[>] (0 : ℝ)) (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · simpa only [Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds
  · have hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
    filter_upwards [hpos] with t ht
    exact Real.sqrt_pos.mpr ht

theorem criticalAnnulus_diverges {n : ℕ} (hn : 2 ≤ n) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (criticalAnnulus n δ) (𝓝[>] 0) atTop := by
  have hi : Tendsto (fun t : ℝ => (Real.sqrt t)⁻¹) (𝓝[>] 0) atTop :=
    tendsto_inv_nhdsGT_zero.comp sqrt_tendsto_positive_zero
  have hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  by_cases h : n % 2 = 0
  · have hm : Tendsto (fun t : ℝ => (Real.sqrt t)⁻¹ + -δ⁻¹) (𝓝[>] 0) atTop :=
      hi.atTop_add tendsto_const_nhds
    exact hm.congr' (hpos.mono fun t ht => by simpa [sub_eq_add_neg] using (even_annulus_value hn h hδ ht).symm)
  · have ho : n % 2 = 1 := by omega
    have hratio : Tendsto (fun t : ℝ => δ / Real.sqrt t) (𝓝[>] 0) atTop := by
      simpa only [div_eq_mul_inv] using hi.const_mul_atTop hδ
    exact (Real.tendsto_log_atTop.comp hratio).congr' (hpos.mono fun t ht =>
      (odd_annulus_value hn ho hδ ht).symm)

end
end LinIsing.ISO
