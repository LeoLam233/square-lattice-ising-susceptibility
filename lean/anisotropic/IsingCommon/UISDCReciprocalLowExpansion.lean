import IsingCommon.UISDCReciprocalLowHaar

/-! UISDC, lines 1170–1181. Identify the Taylor coefficients through degree five
by the leading Haar limit and termwise π-translation. The resulting sixth-order
remainder is on the full complex exterior. -/

namespace LinIsing.UISDC.EqualRatio
noncomputable section

open Set Filter Asymptotics Targets
open scoped Topology BigOperators

theorem reciprocal_low_sixth_factorization :
    ∃ F : ℂ → ℂ, AnalyticAt ℂ F 0 ∧ ∀ᶠ w in 𝓝 0,
      reciprocalLow w = w^4/4 + w^6 * F w := by
  classical
  obtain ⟨F, hF, hTaylor⟩ := reciprocal_low_even_taylor 6
  let a := iteratedDeriv 2 reciprocalLow 0 / 2
  let b := iteratedDeriv 4 reciprocalLow 0 / 24
  have hset : (Finset.range 6).filter Even = {0, 2, 4} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton,
      Nat.even_iff]
    omega
  have hE : ∀ᶠ w in 𝓝 0, reciprocalLow w = w^2*a + w^4*b + w^6*F w := by
    filter_upwards [hTaylor] with w hw
    rw [hw, hset]
    norm_num [a, b, Finset.sum_insert, Nat.factorial, reciprocalLow, smul_eq_mul,
      iteratedDeriv_zero]
    ring
  have ha : a = 0 := by
    have hc : ContinuousAt (fun w : ℂ => a+w^2*b+w^4*F w) 0 :=
      (continuousAt_const.add ((continuousAt_id.pow 2).mul continuousAt_const)).add
        ((continuousAt_id.pow 4).mul hF.continuousAt)
    have hleft : Tendsto (fun w : ℂ => a+w^2*b+w^4*F w) (𝓝[≠] 0) (𝓝 a) := by
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    have hright : Tendsto (fun w : ℂ => (reciprocalLow w / w^4)*w^2)
        (𝓝[≠] 0) (𝓝 0) := by
      have hpow := ((continuousAt_id (x := (0:ℂ))).pow 2).tendsto.mono_left
        (show 𝓝[≠] (0:ℂ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
      simpa using reciprocal_low_leading.mul hpow
    apply tendsto_nhds_unique_of_eventuallyEq hleft hright
    filter_upwards [hE.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin (s := {0}ᶜ)]
      with w hw hz
    rw [hw]
    field_simp [show w ≠ 0 from hz]
  have hb : b = 1/4 := by
    have hc : ContinuousAt (fun w : ℂ => b+w^2*F w) 0 :=
      continuousAt_const.add ((continuousAt_id.pow 2).mul hF.continuousAt)
    have hleft : Tendsto (fun w : ℂ => b+w^2*F w) (𝓝[≠] 0) (𝓝 b) := by
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    apply tendsto_nhds_unique_of_eventuallyEq hleft reciprocal_low_leading
    filter_upwards [hE.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin (s := {0}ᶜ)]
      with w hw hz
    rw [hw, ha, mul_zero, zero_add]
    field_simp [show w ≠ 0 from hz]
  refine ⟨F, hF, ?_⟩
  filter_upwards [hE] with w hw
  rw [hw, ha, hb]
  ring

theorem reciprocal_low_sixth_from_even_taylor :
    (fun w : ℂ => reciprocalLow w - w^4/4) =O[𝓝 0] (fun w : ℂ => w^6) := by
  obtain ⟨F, hF, hE⟩ := reciprocal_low_sixth_factorization
  apply IsBigO.of_bound (‖F 0‖+1)
  have hM : ∀ᶠ w in 𝓝 0, ‖F w‖ < ‖F 0‖+1 :=
    hF.continuousAt.norm.eventually_lt continuousAt_const (by linarith)
  filter_upwards [hE, hM] with w hw hb
  rw [hw, add_sub_cancel_left, norm_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right hb.le (norm_nonneg _)

theorem isotropic_low_sixth_from_haar_and_parity :
    (fun ζ : ℂ => isoReduced .low ζ - 1/(4*ζ^4))
      =O[cocompact ℂ] (fun ζ : ℂ => (ζ⁻¹)^6) := by
  have hinv : Tendsto (fun ζ : ℂ => ζ⁻¹) (cocompact ℂ) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    convert (tendsto_norm_cocompact_atTop (E := ℂ)).inv_tendsto_atTop using 1
    ext ζ
    exact norm_inv ζ
  apply (reciprocal_low_sixth_from_even_taylor.comp_tendsto hinv).congr' _ EventuallyEq.rfl
  filter_upwards [tendsto_norm_cocompact_atTop (eventually_gt_atTop (1:ℝ))] with ζ hζ
  have hz := norm_pos_iff.mp (zero_lt_one.trans hζ)
  simp only [Function.comp_apply, reciprocalLow, ite_eq_right (inv_ne_zero hz), inv_inv,
    div_eq_mul_inv, mul_inv_rev, one_mul, inv_pow]

end
end LinIsing.UISDC.EqualRatio
