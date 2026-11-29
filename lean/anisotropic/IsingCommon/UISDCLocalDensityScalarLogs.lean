import IsingCommon.UISDCLocalDensityControls
import IsingCommon.UISDCLocalPhysicalDensity

/-! Canonical analytic scalar logs for the genuine divided angular factors.
The sinh residual is quadratic after its linear coefficient is removed;
the filled sine log is even and has zero linear coefficient. -/
namespace LinIsing.UISDC.Negative
noncomputable section
open Set Filter Complex Metric
open scoped Topology BigOperators

def sinhLog (γ u : ℂ) : ℂ := log (sinh (γ+u)/sinh γ)
def filledSineLog (u : ℂ) : ℂ := log (2*sineHalfDiv u)

theorem sineHalfDiv_even (z : ℂ) : sineHalfDiv (-z)=sineHalfDiv z := by
  by_cases hz : z=0
  · simp [hz]
  have h := sineHalfDiv_mul (-z)
  rw [show -z/2= -(z/2) by ring,Complex.sin_neg,←sineHalfDiv_mul z] at h
  apply mul_left_cancel₀ hz
  linear_combination -h

theorem scalar_factor_logs {γ : ℂ} (hγ : sinh γ≠0) :
    ∃ r>0, ∃ K>0,∀ z∈ball (0:ℂ) r,
      exp (sinhLog γ z)=sinh (γ+z)/sinh γ ∧
      ‖sinhLog γ z-deriv (sinhLog γ) 0*z‖≤K*‖z‖^2 ∧
      exp (filledSineLog z)=2*sineHalfDiv z ∧ ‖filledSineLog z‖≤K*‖z‖^2 := by
  let A := fun z : ℂ => sinh (γ+z)/sinh γ
  let B := fun z : ℂ => 2*sineHalfDiv z
  have hA : AnalyticAt ℂ A 0 := (Complex.analyticAt_sinh.comp (analyticAt_const.add analyticAt_id)).div_const
  have hB : AnalyticAt ℂ B 0 := analyticAt_const.mul (sineHalfDiv_analytic 0 (mem_univ _))
  have hA₀ : A 0=1 := by simp [A,hγ]
  have hB₀ : B 0=1 := by dsimp [B];rw [sineHalfDiv_zero];norm_num
  have ha : AnalyticAt ℂ (sinhLog γ) 0 := hA.clog (hA₀.symm ▸ one_mem_slitPlane)
  have hb : AnalyticAt ℂ filledSineLog 0 := hB.clog (hB₀.symm ▸ one_mem_slitPlane)
  have h₁ : sinhLog γ 0=0 := by change log (A 0)=0;rw [hA₀,Complex.log_one]
  have h₂ : filledSineLog 0=0 := by change log (B 0)=0;rw [hB₀,Complex.log_one]
  let R := fun z : ℂ => sinhLog γ z-deriv (sinhLog γ) 0*z
  have hR : AnalyticAt ℂ R 0 := ha.sub (analyticAt_const.mul analyticAt_id)
  have hd : deriv R 0=0 := by
    have h := ha.differentiableAt.hasDerivAt.sub (hasDerivAt_const_mul (x:=(0:ℂ)) (deriv (sinhLog γ) 0))
    exact h.deriv.trans (sub_self _)
  have hR₀ : R 0=0 := by simp [R,h₁]
  have hdb : deriv filledSineLog 0=0 := deriv_zero_of_even hb.differentiableAt (fun z => by simp [filledSineLog,sineHalfDiv_even])
  obtain ⟨r₁,K₁,hr₁,hK₁,_,h₁q⟩ := analytic_scalar_quadratic_of_deriv_zero hR hd
  obtain ⟨r₂,K₂,hr₂,hK₂,_,h₂q⟩ := analytic_scalar_quadratic_of_deriv_zero hb hdb
  have hn := (hA.continuousAt.eventually_ne (hA₀.trans_ne one_ne_zero)).and
    (hB.continuousAt.eventually_ne (hB₀.trans_ne one_ne_zero))
  obtain ⟨r₃,hr₃,h₃⟩ := Metric.eventually_nhds_iff.mp hn
  let r := min r₁ (min r₂ r₃)
  refine ⟨r,lt_min hr₁ (lt_min hr₂ hr₃),K₁+K₂,add_pos hK₁ hK₂,?_⟩
  intro z hz
  have hne := h₃ ((mem_ball.mp hz).trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  have hsq₁ := h₁q z (ball_subset_ball (min_le_left _ _) hz)
  have hsq₂ := h₂q z (ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hz)
  rw [hR₀,sub_zero,sub_zero] at hsq₁
  rw [h₂,sub_zero,sub_zero] at hsq₂
  exact ⟨exp_log hne.1,hsq₁.trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)),
    exp_log hne.2, hsq₂.trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))⟩

end
end LinIsing.UISDC.Negative
