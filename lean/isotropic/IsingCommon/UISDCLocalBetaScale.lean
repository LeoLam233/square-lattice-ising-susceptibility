import IsingCommon.UISDCLocalBetaRadialLaw

/-! Uniform Q comparable to x/n in the genuine positive beta coordinates.
The physical Hessian and the exact trigonometric tau, not an asymptotic
surrogate radial parameter, enter the bounds. -/
namespace LinIsing.UISDC.Negative
noncomputable section
open Set Filter MeasureTheory Complex Fourth IsingBulk.AnisoF002.NegativeHT.Angular
open scoped Topology

theorem hessian_real_bounds {d : ℕ} {F : Family d} (hF : Admissible F) :
    ∀ᶠ n : ℕ in atTop, ∀ η∈parameterSet F,1/2≤(modelH F η n).re ∧ (modelH F η n).re≤2 := by
  obtain ⟨C,_,h⟩ := hessian_close_uniform hF
  obtain ⟨N,hN⟩ := exists_nat_gt C
  filter_upwards [h,eventually_ge_atTop N,eventually_ge_atTop (1:ℕ)] with n h hn hn1
  intro η hη
  obtain ⟨hd,hr,_⟩ := h η hη
  have h1 : (1:ℝ)≤n := by exact_mod_cast hn1
  have h2 : (N:ℝ)≤n := by exact_mod_cast hn
  have ht : C/(n:ℝ)^2≤1 := (div_le_one (by positivity)).mpr (by nlinarith only [hN,h2,mul_nonneg (sub_nonneg.mpr h1) (by positivity : 0≤(n:ℝ))])
  have h3 := (Complex.abs_re_le_norm (modelH F η n-1)).trans (hd.trans ht)
  simp only [Complex.sub_re,Complex.one_re] at h3
  exact ⟨hr,by linarith only [(abs_le.mp h3).2]⟩

theorem radial_scale_bounds {n : ℕ} (hn : 0<n) {a : ℝ} (hlo : 1/2≤a) (hhi : a≤2) :
    (n:ℝ)/(2*Real.pi^2)≤betaRadialScale n a ∧ betaRadialScale n a≤(n:ℝ)/2 := by
  have hn' : 0<(n:ℝ) := by exact_mod_cast hn
  have hτ := IsingBulk.Anisotropic.NegativeDominance.tau_pos n hn
  obtain ⟨hl,hh⟩ := IsingBulk.Anisotropic.NegativeDominance.tau_bounds n hn
  have hden : 0<2*(n:ℝ)*tau n := by positivity
  have hL : 4/(n:ℝ)≤2*(n:ℝ)*tau n := calc
    4/(n:ℝ) = (2*(n:ℝ))*(2/(n:ℝ)^2) := by field_simp;norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left hl (by positivity)
  have hU : 2*(n:ℝ)*tau n≤Real.pi^2/(n:ℝ) := calc
    _ ≤ 2*(n:ℝ)*(Real.pi^2/(2*(n:ℝ)^2)) := mul_le_mul_of_nonneg_left hh (by positivity)
    _ = _ := by field_simp
  constructor
  · calc (n:ℝ)/(2*Real.pi^2) = (1/2)/(Real.pi^2/(n:ℝ)) := by field_simp
         _ ≤ a/(2*(n:ℝ)*tau n) := div_le_div₀ (by linarith only [hlo]) hlo hden hU
  · calc betaRadialScale n a ≤ 2/(4/(n:ℝ)) := div_le_div₀ (by norm_num) hhi (by positivity) hL
         _ = _ := by field_simp;norm_num

theorem physical_radial_size {m : ℕ} {F : Family m} (hF : Admissible F) :
    ∀ᶠ n : ℕ in atTop, ∀ η∈parameterSet F,∀ Q : ℝ, 0≤Q →
      let x := betaRadialScale n (modelH F η n).re*Q
      2*x/(n:ℝ)≤Q ∧ Q≤2*Real.pi^2*x/(n:ℝ) := by
  filter_upwards [hessian_real_bounds hF,eventually_ge_atTop (1:ℕ)] with n h hn
  intro η hη Q hQ
  have hn' : 0<(n:ℝ) := by exact_mod_cast (by omega : 0<n)
  let k := betaRadialScale n (modelH F η n).re
  obtain ⟨hl,hu⟩ := radial_scale_bounds (by omega : 0<n) (h η hη).1 (h η hη).2
  have hP : 0<2*Real.pi^2 := by positivity
  have hL : (n:ℝ)≤k*(2*Real.pi^2) := (div_le_iff₀ hP).mp hl
  have hU : k*2≤(n:ℝ) := (le_div_iff₀ (by norm_num : (0:ℝ)<2)).mp hu
  constructor
  · apply (div_le_iff₀ hn').mpr
    nlinarith only [mul_le_mul_of_nonneg_right hU hQ]
  · apply (le_div_iff₀ hn').mpr
    nlinarith only [mul_le_mul_of_nonneg_right hL hQ]

end
end LinIsing.UISDC.Negative
