import IsingCommon.UISDCLocalWindingSeries

/-! The convergent inverse-square series give the O(1) total of the
three centered normalization costs used by the adjacent model bound. -/
namespace LinIsing.UISDC.Negative.WindingSeries
noncomputable section
open Set Complex Filter
open scoped Topology

theorem linear_bound_at_inverse_squares {g : ℂ→ℂ} (hg : AnalyticAt ℂ g 0) (hg0 : g 0=0) :
    ∃ C>0, ∀ᶠ n : ℕ in atTop, |(g (windingParameter n^2)).re|≤C/(n:ℝ)^2 := by
  obtain ⟨C,hC,h⟩ := IsingBulk.Anisotropic.NegativeDominance.analytic_locally_linear_bound hg
  have hsq : Tendsto (fun n : ℕ => windingParameter n^2) atTop (𝓝 0) := by simpa using winding_parameter_zero.pow 2
  refine ⟨C,hC,?_⟩
  filter_upwards [hsq.eventually h] with n hn
  have hh := (Complex.abs_re_le_norm (g (windingParameter n^2))).trans (by simpa only [hg0,sub_zero] using hn)
  simpa [windingParameter,norm_pow,norm_inv,div_eq_mul_inv,inv_pow] using hh

theorem tau_normalization_log (n : ℕ) (hn : 0<n) :
    Real.log (Real.pi^2/2)-2*Real.log n-Real.log (tau n)=
      -Real.log (2*(n:ℝ)^2*tau n/Real.pi^2) := by
  have hnR : (n:ℝ)≠0 := Nat.cast_ne_zero.mpr hn.ne'
  have hτ : tau n≠0 := (IsingBulk.Anisotropic.NegativeDominance.tau_pos n hn).ne'
  have hπ := Real.pi_ne_zero
  have h2 : (2:ℝ)≠0 := by norm_num
  rw [Real.log_div (pow_ne_zero _ hπ) h2,
    Real.log_div (mul_ne_zero (mul_ne_zero h2 (pow_ne_zero _ hnR)) hτ) (pow_ne_zero _ hπ),
    Real.log_mul (mul_ne_zero h2 (pow_ne_zero _ hnR)) hτ,Real.log_mul h2 (pow_ne_zero _ hnR)]
  simp only [Real.log_pow,Nat.cast_ofNat]
  ring

theorem physical_model_error_from_series (B : ℂ→ℂ) (φ : ℝ) (hB : AnalyticAt ℂ B 0) (hB0 : B 0≠0) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ n : ℕ in atTop, Odd n →
      |IsingBulk.Anisotropic.NegativeDominance.modelAnalyticError (B 0) (B (tau n:ℂ))
          (IsingBulk.Anisotropic.NegativeDominance.hessianFactor (B (tau n:ℂ)) (Real.cos φ) (Real.sin φ) n) n|≤C := by
  obtain ⟨g,h,t,⟨hg,hg0⟩,⟨hh,hh0⟩,⟨ht,ht0⟩,hactual⟩ := actual_correction_series B φ hB hB0
  obtain ⟨CB,hCB,hg'⟩ := linear_bound_at_inverse_squares hg hg0
  obtain ⟨CH,hCH,hh'⟩ := linear_bound_at_inverse_squares hh hh0
  obtain ⟨CT,hCT,ht'⟩ := linear_bound_at_inverse_squares ht ht0
  refine ⟨CB+CH+CT,by positivity,?_⟩
  filter_upwards [hactual,hg',hh',ht',eventually_ge_atTop (1:ℕ)] with n ha h₁ h₂ h₃ hn ho
  rw [ha.1] at h₁
  rw [ha.2.1] at h₂
  rw [ha.2.2] at h₃
  have hτ : |Real.log (Real.pi^2/2)-2*Real.log n-Real.log (tau n)|≤CT/(n:ℝ)^2 := by
    rw [tau_normalization_log n hn,abs_neg]
    exact h₃
  exact IsingBulk.Anisotropic.NegativeDominance.modelAnalyticError_bound _ _ _ n hn ho CB CH CT h₁ h₂ hτ

end
end LinIsing.UISDC.Negative.WindingSeries
