import IsingCommon.UISDCFarHighSeries
import IsingCommon.ISOReflection
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! UISDC, lines 1159–1181. The translation of all physical angles by π
fixes every even coefficient. In the coordinate w = 1/ζ, the actual low-temperature
sum extends across 0, and its Taylor expansion has only even powers. -/

namespace LinIsing.UISDC.EqualRatio
noncomputable section

open Set Filter Targets
open scoped Topology BigOperators

theorem isotropic_even_coefficient_reflection {ζ : ℂ} (hζ : ζ ≠ 0)
    (hunit : ‖ζ‖ ≠ 1) (N : ℕ) (hN : Even N) :
    isoCoefficient N (-ζ) = isoCoefficient N ζ := by
  have hneg : -ζ + (-ζ)⁻¹ = -(ISO.energy ζ) := by simp [ISO.energy, add_comm]
  rw [manuscript_coefficient (neg_ne_zero.mpr hζ) (by simpa only [norm_neg] using hunit),
    manuscript_coefficient hζ hunit, hneg]
  change ISO.particleCoefficient .plus N (-ISO.energy ζ) = ISO.particleCoefficient .plus N (ISO.energy ζ)
  simpa only [ISO.parityCharacter, ite_eq_left hN, hN.neg_one_pow, one_mul] using
    ISO.particle_reflection N (ISO.energy_mem_slit hζ hunit)

theorem isotropic_low_even_from_particles {ζ : ℂ} (hζ : 1 < ‖ζ‖) :
    isoReduced .low (-ζ) = isoReduced .low ζ := by
  have hz := norm_pos_iff.mp (zero_lt_one.trans hζ)
  have hsum : (∑' k : ℕ, isoCoefficient (2*k+2) (-ζ)) =
      ∑' k : ℕ, isoCoefficient (2*k+2) ζ := by
    apply tsum_congr
    intro k
    exact isotropic_even_coefficient_reflection hz hζ.ne' _ ⟨k+1, by omega⟩
  simp only [isoReduced, show (-ζ)^4 = ζ^4 by ring, hsum]

/-- The reciprocal chart, filled at infinity by the limit of the low-temperature sum. -/
def reciprocalLow (w : ℂ) : ℂ := if w = 0 then 0 else isoReduced .low w⁻¹

theorem reciprocal_low_fourth_bound {w : ℂ} (hw : ‖w‖ < 1/64) :
    ‖reciprocalLow w‖ ≤ 4*(32*‖w‖)^4 := by
  by_cases hz : w = 0
  · simp [hz, reciprocalLow]
  have hfar : 64 < ‖w⁻¹‖ := by
    rw [norm_inv, ← one_div]
    apply (lt_div_iff₀ (norm_pos_iff.mpr hz)).mpr
    linarith
  have ht := isotropic_far_tail_bound hfar (m := 2) (by omega)
  rw [norm_inv, div_inv_eq_mul] at ht
  norm_num only [Nat.reducePow] at ht
  rw [reciprocalLow, ite_eq_right hz, isoReduced, show ((w⁻¹)^4)⁻¹ = w^4 by simp, norm_mul]
  calc
    _ ≤ 2*(2*(32*‖w‖)^4) :=
      mul_le_mul (isotropic_high_fourth_root_bound (by linarith : ‖w‖ ≤ 1))
        ht (norm_nonneg _) (by norm_num)
    _ = _ := by ring

theorem reciprocal_low_analytic : AnalyticOnNhd ℂ reciprocalLow disk := by
  have hpunct {w : ℂ} (hz : w ≠ 0) (hw : ‖w‖ < 1) :
      AnalyticAt ℂ reciprocalLow w := by
    have houter : 1 < ‖w⁻¹‖ := by
      rw [norm_inv]
      exact (one_lt_inv₀ (norm_pos_iff.mpr hz)).mpr hw
    have ha := (physical_equal_forms .low).1 w⁻¹ houter
    apply (ha.comp (f := fun u : ℂ => u⁻¹) (analyticAt_id.inv hz)).congr
    exact (eventually_ne_nhds hz).mono (fun u hu => by simp [reciprocalLow, hu])
  intro w hw
  by_cases hz : w = 0
  · subst w
    have hsmall : ∀ᶠ u : ℂ in 𝓝 0, ‖u‖ < 1/64 :=
      (isOpen_lt continuous_norm continuous_const).mem_nhds (by norm_num)
    have hc : ContinuousAt reciprocalLow 0 := by
      rw [continuousAt_iff_punctured_nhds, show reciprocalLow 0 = 0 by simp [reciprocalLow],
        tendsto_zero_iff_norm_tendsto_zero]
      apply squeeze_zero' (g := fun u : ℂ => 4*(32*‖u‖)^4)
        (Eventually.of_forall (fun _ => norm_nonneg _))
      · exact (hsmall.filter_mono nhdsWithin_le_nhds).mono (fun _ h => reciprocal_low_fourth_bound h)
      · have H : ContinuousAt (fun u : ℂ => (4:ℝ)*(32*‖u‖)^4) 0 := by fun_prop
        simpa using H.tendsto.mono_left nhdsWithin_le_nhds
    apply Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt _ hc
    filter_upwards [hsmall.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin (s := {0}ᶜ)]
      with u hu hne
    exact (hpunct (show u ≠ 0 from hne) (by linarith)).differentiableAt
  · exact hpunct hz hw

theorem reciprocal_low_even {w : ℂ} (hw : w ∈ disk) : reciprocalLow (-w) = reciprocalLow w := by
  by_cases hz : w = 0
  · simp [hz]
  have houter : 1 < ‖w⁻¹‖ := by
    rw [norm_inv]
    exact (one_lt_inv₀ (norm_pos_iff.mpr hz)).mpr hw
  simpa only [reciprocalLow, ite_eq_right hz, ite_eq_right (neg_ne_zero.mpr hz), inv_neg] using
    isotropic_low_even_from_particles houter

theorem reciprocal_low_odd_derivative (n : ℕ) (hn : Odd n) :
    iteratedDeriv n reciprocalLow 0 = 0 := by
  have he : (fun u : ℂ => reciprocalLow (-u)) =ᶠ[𝓝 0] reciprocalLow := by
    have h : ∀ᶠ u : ℂ in 𝓝 0, ‖u‖ < 1 :=
      (isOpen_lt continuous_norm continuous_const).mem_nhds (by norm_num)
    exact h.mono (fun _ hu => reciprocal_low_even hu)
  have hh := iteratedDeriv_comp_neg n reciprocalLow (0 : ℂ)
  rw [Filter.EventuallyEq.iteratedDeriv_eq n he] at hh
  simp only [neg_zero, hn.neg_one_pow, neg_one_smul] at hh
  linear_combination hh / 2

theorem reciprocal_low_even_taylor (n : ℕ) :
    ∃ F : ℂ → ℂ, AnalyticAt ℂ F 0 ∧ ∀ᶠ w in 𝓝 0,
      reciprocalLow w =
        (∑ i ∈ (Finset.range n).filter Even, (w^i / i.factorial) • iteratedDeriv i reciprocalLow 0)
          + w^n • F w := by
  classical
  have h0 : (0 : ℂ) ∈ disk := by simp [disk]
  obtain ⟨F, hF, hTaylor⟩ := (reciprocal_low_analytic 0 h0).exists_eventuallyEq_sum_add_pow_mul n
  refine ⟨F, hF, ?_⟩
  filter_upwards [hTaylor] with w hw
  rw [hw, Finset.sum_filter]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : Even i
  · rw [ite_eq_left hi]
  · rw [ite_eq_right hi, reciprocal_low_odd_derivative i (Nat.not_even_iff_odd.mp hi), smul_zero]

end
end LinIsing.UISDC.EqualRatio
