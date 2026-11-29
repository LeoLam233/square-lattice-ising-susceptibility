import IsingCommon.ISOSiteMarginal
import Mathlib.Analysis.Fourier.AddCircle

/-! Evaluate the physical last-angle Fourier series on both sign
hyperplanes. Its coefficients are the actual site integrals, with their
factorial and 2π normalizations, and with the original sign of b. -/
namespace LinIsing.ISO

noncomputable section
open MeasureTheory Set Function AddCircle
open scoped Topology BigOperators

private abbrev period : ℝ := 2*Real.pi
private instance : Fact (0<period) := ⟨Real.two_pi_pos⟩

def marginalOnCircle (m A : ℕ) (E : ℂ) (hc : Continuous (siteBase (N:=m+1) A E)) :
    C(AddCircle period,ℂ) where
  toFun := (siteMarginal_periodic m A E).lift
  continuous_toFun := by
    apply (QuotientAddGroup.isQuotientMap_mk (AddSubgroup.zmultiples period)).continuous_iff.mpr
    exact siteMarginal_continuous hc

theorem fourier_full_period (b : ℤ) (θ : ℝ) :
    fourier b (θ : AddCircle period)=angularCharacter b θ := by
  rw [fourier_coe_apply]
  unfold angularCharacter anglePoint
  rw [←Complex.exp_int_mul]
  congr 1
  dsimp [period]
  push_cast
  field_simp [Real.pi_ne_zero]

theorem site_fourierCoefficient {m A : ℕ} {E : ℂ} (hc : Continuous (siteBase (N:=m+1) A E)) (b : ℤ) :
    fourierCoeff (marginalOnCircle m A E hc) (-b)=siteCoefficient (m+1) A b E := by
  rw [fourierCoeff_eq_intervalIntegral _ _ (-Real.pi),siteCoefficient_eq_marginal A b E hc]
  have hend : -Real.pi+period=Real.pi := by unfold period; ring
  rw [hend,intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),←integral_Icc_eq_integral_Ioc]
  simp only [neg_neg,smul_eq_mul,fourier_full_period]
  change (1/period) • (∫ θ in angleWindow, angularCharacter b θ*siteMarginal m A E θ)=_
  rw [Complex.real_smul,Complex.ofReal_div,Complex.ofReal_one]
  simp [period,div_eq_inv_mul]

theorem angularCharacter_inverse_sign (σ : Sign) (b : ℤ) :
    angularCharacter (-b) (signAngle σ)=signValue σ ^ b := by
  unfold angularCharacter
  have hs : anglePoint ((signAngle σ:ℝ):ℂ)=signValue σ := by cases σ <;> simp [anglePoint,signAngle,signValue,Complex.exp_pi_mul_I]
  rw [hs,zpow_neg,←inv_zpow]
  have hi : (signValue σ)⁻¹=signValue σ := by cases σ <;> norm_num [signValue]
  rw [hi]

theorem physical_site_sum_second_coordinate {m A : ℕ} {E : ℂ} (hc : Continuous (siteBase (N:=m+1) A E))
    (hs : Summable (fun b : ℤ => siteCoefficient (m+1) A b E)) (σ : Sign) :
    HasSum (fun b : ℤ => signValue σ^b * siteCoefficient (m+1) A b E) (siteMarginal m A E (signAngle σ)) := by
  let F := marginalOnCircle m A E hc
  have hcoeff (b : ℤ) : fourierCoeff F b=siteCoefficient (m+1) A (-b) E := by simpa [F] using site_fourierCoefficient hc (-b)
  have hsum : Summable (fourierCoeff F) := by
    have he : fourierCoeff F = (fun b => siteCoefficient (m+1) A b E) ∘ (Equiv.neg ℤ) := funext hcoeff
    rw [he]
    exact (Equiv.neg ℤ).summable_iff.mpr hs
  have h := has_pointwise_sum_fourier_series_of_summable hsum ((signAngle σ:ℝ) : AddCircle period)
  have hh := (Equiv.neg ℤ).hasSum_iff.mpr h
  change HasSum (fun b : ℤ => fourierCoeff F (-b) * fourier (-b) ((signAngle σ:ℝ):AddCircle period)) (siteMarginal m A E (signAngle σ)) at hh
  simpa only [hcoeff,neg_neg,fourier_full_period,angularCharacter_inverse_sign,mul_comm] using hh

end
end LinIsing.ISO
