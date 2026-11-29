import IsingCommon.UISDCLocalAngularFactorLogs
import IsingCommon.UISDCLocalPhysicalModeErrors

/-! The original complete angular factor has a single normalized logarithm
on the first winding, obtained from the true zero-sum modes. -/
namespace LinIsing.UISDC.Negative
noncomputable section
open Set Filter Complex Metric
open IsingBulk.AnisoF002.Isotropic
open scoped Topology BigOperators

theorem physical_angular_log {s : ℕ} {F : Family s} (hF : Admissible F) {η : Fin s→ℂ}
    (hη : η∈parameterSet F) {L : ℝ} (hL : 0<L) :
    ∃ σ>0, ∃ K>0,∀ᶠ n : ℕ in atTop,∀ v : Fin n→ℂ,∀ t : ℂ,
      displacementSquare n v<σ → ‖t-(tau n:ℂ)‖≤L*displacementSquare n v/(n:ℝ) →
      windingField F η v t=0 →
      let γ := (phase F:ℂ)*I
      let e := modeError F η t v
      angularProduct γ v e=(sinh γ)⁻¹^n*(((1/2:ℂ)^2/(sinh γ)^2)^(n.choose 2))*exp (angularLog γ v e) ∧
      ‖angularLog γ v e‖≤K*(n:ℝ)*displacementSquare n v := by
  let γ := (phase F:ℂ)*I
  have hγ : sinh γ≠0 := by
    dsimp [γ]
    rw [sinh_mul_I,←ofReal_sin]
    exact mul_ne_zero (ofReal_ne_zero.mpr (admissible_sine_pos hF).ne') I_ne_zero
  obtain ⟨r,hr,K,hK,hlog⟩ := scalar_factor_logs hγ
  obtain ⟨S,hS,C,hC,hE⟩ := physical_phase_moment hF hη hL
  let σ := min S (min ((r/4)^2) ((r/2)^2/(3*C)))
  have hσ : 0<σ := lt_min hS (lt_min (by positivity) (by positivity))
  refine ⟨σ,hσ,K*(9*C+4),by positivity,?_⟩
  filter_upwards [hE,eventually_ge_atTop (1:ℕ)] with n hE hn
  intro v t hv hu hroot
  let Q := displacementSquare n v
  let e := modeError F η t v
  obtain ⟨hz,_,hm⟩ := hE v t (hv.trans_le (min_le_left _ _)) hu hroot
  have hp := (lt_min_iff.mp (lt_min_iff.mp hv).2)
  have hq := (lt_div_iff₀ (by positivity : 0<3*C)).mp hp.2
  have hie (i : Fin n) : ‖e i‖<r/2 := by
    have h : ‖e i‖^2≤∑ i,‖e i‖^2 := Finset.single_le_sum (fun i (_:i∈Finset.univ) => sq_nonneg ‖e i‖) (Finset.mem_univ i)
    change (∑ i,‖e i‖^2)≤3*C*Q at hm
    change Q*(3*C)<(r/2)^2 at hq
    nlinarith only [h,hm,hq,hr,norm_nonneg (e i)]
  have hiv (i : Fin n) : ‖v i‖<r/4 := by
    have h : ‖v i‖^2≤displacementSquare n v := Finset.single_le_sum (fun j (_:j∈Finset.univ) => sq_nonneg ‖v j‖) (Finset.mem_univ i)
    nlinarith only [h,hp.1,hr,norm_nonneg (v i)]
  have h₁ (i : Fin n) := hlog (e i) (mem_ball_zero_iff.mpr (show ‖e i‖<r by linarith only [hie i,hr]))
  have h₂ (p : Fin n×Fin n) := hlog (v p.1-v p.2) (mem_ball_zero_iff.mpr ((norm_sub_le _ _).trans_lt (by linarith only [hiv p.1,hiv p.2,hr])))
  have h₃ (p : Fin n×Fin n) := hlog ((e p.1+e p.2)/2) (mem_ball_zero_iff.mpr (by
    rw [norm_div,Complex.norm_ofNat,div_lt_iff₀ (by norm_num : (0:ℝ)<2)]
    exact (norm_add_le _ _).trans_lt (by linarith only [hie p.1,hie p.2,hr])))
  refine ⟨angular_product_logs γ v e hγ (fun i => (h₁ i).1) (fun p _ => (h₂ p).2.2.1) (fun p _ => (h₃ p).1),?_⟩
  have hnorm := angular_log_estimate γ v e hK.le hz (fun i => (h₁ i).2.1) (fun p _ => (h₂ p).2.2.2) (fun p _ => (h₃ p).2.1)
  change (∑ i,‖e i‖^2)≤3*C*Q at hm
  change ‖angularLog γ v e‖≤K*(∑ i,‖e i‖^2)+4*K*(n:ℝ)*Q+2*K*(n:ℝ)*(∑ i,‖e i‖^2) at hnorm
  have hnr : 1≤(n:ℝ) := by exact_mod_cast hn
  have Qnon : 0≤Q := displacementSquare_nonneg n v
  have hQn : 3*C*Q≤3*C*(n:ℝ)*Q := by
    have hh := mul_le_mul_of_nonneg_right hnr (mul_nonneg (by positivity : 0≤3*C) Qnon)
    linarith
  apply hnorm.trans
  linarith only [mul_le_mul_of_nonneg_left (hm.trans hQn) hK.le,
    mul_le_mul_of_nonneg_left hm (show 0≤2*K*(n:ℝ) by positivity)]

end
end LinIsing.UISDC.Negative
