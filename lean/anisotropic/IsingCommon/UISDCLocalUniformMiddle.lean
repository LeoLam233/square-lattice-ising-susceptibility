import IsingCommon.UISDCLocalMiddleScales

/-! Every index in any fixed two-sided manuscript middle window satisfies both hypotheses for the sharp relative error, on the same jet scale. -/
namespace LinIsing.UISDC.Negative
noncomputable section
open Set Filter
open scoped Topology

theorem middle_winding_scales {θ κ : ℝ} (hθ : 0<θ) (hκ : 0<κ) :
    ∀ᶠ j : ℕ in atTop, 0<j ∧ ∀ n : ℕ,middle θ n j → (n:ℝ)/Real.sqrt j≤κ ∧ Real.log j<n := by
  have hL := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop (max 1 (1/(θ*κ^2)))
  have h0 := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 3 one_ne_zero).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have h3 := h0.eventually_lt_const hθ
  filter_upwards [hL,h3,eventually_ge_atTop (1:ℕ)] with j hL h3 hj
  let L := Real.log (j:ℝ)
  let J := (j:ℝ)
  have hJ : 0<J := by dsimp only [J];exact_mod_cast hj
  have hLp : 0<L := zero_lt_one.trans_le ((le_max_left _ _).trans hL)
  have hθκ : 0<θ*κ^2 := mul_pos hθ (sq_pos_of_pos hκ)
  have hκL := (div_le_iff₀ hθκ).mp ((le_max_right _ _).trans hL)
  have hscale : 1≤L*θ*κ^2 := by
    rw [mul_assoc]
    exact hκL
  have h3' : L^3<θ*J := by
    apply (div_lt_iff₀ hJ).mp
    simpa only [Function.comp_apply,one_mul,add_zero] using h3
  refine ⟨hj,?_⟩
  intro n hn
  let N := (n:ℝ)
  have hlo : θ*J≤N^2*L := by
    have he : θ*J/L≤N^2 := by rw [mul_div_assoc];exact hn.1
    exact (div_le_iff₀ hLp).mp he
  have hhi : N^2*(L*θ)≤J := by
    have he := (le_div_iff₀ hθ).mp hn.2
    have hh := (le_div_iff₀ hLp).mp he
    convert hh using 1
    ring
  have hs := Real.sqrt_pos.mpr hJ
  have hs₂ := Real.sq_sqrt hJ.le
  constructor
  · apply (div_le_iff₀ hs).mpr
    have hmul : N^2≤N^2*(L*θ*κ^2) := (le_mul_of_one_le_right (sq_nonneg N) hscale)
    have hh := mul_le_mul_of_nonneg_right hhi (sq_nonneg κ)
    have hr : N^2≤(κ*Real.sqrt J)^2 := hmul.trans (by rw [mul_pow,hs₂];nlinarith only [hh])
    exact le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg hκ.le hs.le) hr
  · have he : L^2<N^2 := (mul_lt_mul_iff_left₀ hLp).mp (by nlinarith only [h3',hlo] : L^2*L<N^2*L)
    exact lt_of_pow_lt_pow_left₀ 2 (Nat.cast_nonneg n) he

end
end LinIsing.UISDC.Negative
