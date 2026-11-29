import IsingCommon.UISDCLocalResonantOrder

/-! The whole retained window has sufficiently large particle order and
lies inside the uniform adjacent-model range. This calculation is made
simultaneously for every middle index, at the prescribed J data. -/
namespace LinIsing.UISDC.Negative
noncomputable section
open Set Filter
open scoped Topology

theorem all_middle_orders_eventually (N : ℕ) :
    ∀ᶠ j : ℕ in atTop, 1≤j ∧ 16≤Real.log (j:ℝ) ∧ ∀ m : ℕ, middle (1/16) m j →
      N≤m ∧ (m:ℝ)^2≤j ∧ (j:ℝ)≤(m:ℝ)^3 := by
  have hL := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop
    (max 16 (N:ℝ))
  have h3 := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 3 one_ne_zero).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  have he := h3.eventually_le_const (by norm_num : (0:ℝ)<1/4096)
  filter_upwards [eventually_ge_atTop (1:ℕ),hL,he] with j hj hL h3
  let L := Real.log (j:ℝ)
  change max 16 (N:ℝ)≤L at hL
  have hL16 : 16≤L := (le_max_left _ _).trans hL
  have hLN : (N:ℝ)≤L := (le_max_right _ _).trans hL
  have hLp : 0<L := by linarith
  have hjp : (0:ℝ)<j := by exact_mod_cast hj
  have hw : 4096*L^3≤j := by
    have h : L^3/(j:ℝ)≤1/4096 := by simpa only [Function.comp_apply,one_mul,add_zero] using h3
    linarith [(div_le_iff₀ hjp).mp h]
  refine ⟨hj,hL16,?_⟩
  intro m hm
  obtain ⟨hl,hu⟩ := hm
  change 1/16*((j:ℝ)/L)≤(m:ℝ)^2 at hl
  change (m:ℝ)^2≤((j:ℝ)/L)/(1/16) at hu
  have hlow : (j:ℝ)≤16*(m:ℝ)^2*L := (div_le_iff₀ hLp).mp (by linarith : (j:ℝ)/L≤16*(m:ℝ)^2)
  have hupp : (m:ℝ)^2*L≤16*(j:ℝ) := by
    have h : (m:ℝ)^2/16≤(j:ℝ)/L := by linarith
    linarith [(le_div_iff₀ hLp).mp h]
  have hmpos : 0≤(m:ℝ) := by positivity
  have hquad : (16*L)^2≤(m:ℝ)^2 := by
    apply (mul_le_mul_iff_left₀ hLp).mp
    nlinarith [hw,hlow]
  have hml : 16*L≤(m:ℝ) := by nlinarith [hquad]
  refine ⟨by exact_mod_cast (by linarith : (N:ℝ)≤m),?_,?_⟩
  · have h := mul_le_mul_of_nonneg_left hL16 (sq_nonneg (m:ℝ))
    nlinarith [hupp,h]
  · calc
      (j:ℝ) ≤ 16*(m:ℝ)^2*L := hlow
      _ ≤ (m:ℝ)^3 := by nlinarith [mul_le_mul_of_nonneg_left hml (sq_nonneg (m:ℝ))]

end
end LinIsing.UISDC.Negative
