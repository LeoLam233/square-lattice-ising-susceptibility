import IsingCommon.ISORawPair
import IsingCommon.ISOSiteFourier
import IsingCommon.ISOOrigin

/-! Equations (1) and (2) with the original sine/hyperbolic sine kernel,
the logarithmic physical γ, both temperature parities and both
fourth-root normalizations. -/
namespace LinIsing.ISO
noncomputable section
open Set Filter Complex MeasureTheory
open scoped Topology BigOperators

def physicalGamma (E : ℂ) (q : ℝ) : ℂ := -Complex.log (angleRoot E q)

theorem physical_gamma_root {E : ℂ} (hE : E∈slitEnergySet) (q : ℝ) :
    Complex.exp (-physicalGamma E q)=angleRoot E q := by
  unfold physicalGamma
  rw [neg_neg,Complex.exp_log]
  simpa only [angleRoot,←Complex.ofReal_cos] using dispersion_ne_zero (diskRoot_spec (energy_angle_offSegment hE q)).1

def rawSiteIntegral (N A : ℕ) (B : ℤ) (E : ℂ) : ℂ :=
  ((N.factorial:ℂ)*(2*(Real.pi:ℂ))^N)⁻¹*∫ q in angularCube N,
    pairProduct (fun i j => (Complex.sin (((q i:ℂ)-(q j:ℂ))/2)/
      Complex.sinh ((physicalGamma E (q i)+physicalGamma E (q j))/2))^2)*
    ∏ i,Complex.exp (-physicalGamma E (q i))^A*anglePoint (q i)^B*(Complex.sinh (physicalGamma E (q i)))⁻¹

theorem raw_site_integral_eq {E : ℂ} (hE : E∈slitEnergySet) (N A : ℕ) (B : ℤ) :
    rawSiteIntegral N A B E=siteCoefficient N A B E := by
  unfold rawSiteIntegral siteCoefficient
  congr 1
  apply setIntegral_congr_fun (cube_compact N).measurableSet
  intro q _
  have hu (i : Fin N) : ‖angleRoot E (q i)‖<1 := by simpa only [angleRoot,←Complex.ofReal_cos] using (diskRoot_spec (energy_angle_offSegment hE (q i))).2
  have hp (i j : Fin N) := raw_pair_squared (q i) (q j) (physicalGamma E (q i)) (physicalGamma E (q j))
    (by rw [physical_gamma_root hE,physical_gamma_root hE]; exact reciprocal_gap_in_disk (hu i) (hu j))
  have hb (i : Fin N) := oneBody_exp_neg (physicalGamma E (q i))
    (by rw [physical_gamma_root hE,pow_two]; exact reciprocal_gap_in_disk (hu i) (hu i))
  simp only [actualPairs,hp,hb,physical_gamma_root hE]

theorem real_site_expansion_raw (hpub : PublishedSiteExpansion) (p : Phase) (s : ℝ) (hs : s∈realInterval p) (z : Site) :
    HasSum (fun m : ℕ => prefactor p (s:ℂ)*rawSiteIntegral (particleNumber p m) z.1.natAbs z.2 (energy (s:ℂ))) (realConnected p s z:ℂ) := by
  have h := physical_fourier_site_input hpub p s hs z
  have hE : energy (s:ℂ)∈slitEnergySet := by
    rw [show energy (s:ℂ)=((s+s⁻¹:ℝ):ℂ) by simp [energy]]
    exact Or.inr ((energy_real_gt_two hs).trans_le (le_abs_self _))
  simpa only [raw_site_integral_eq hE] using h

theorem normalized_fourth_roots :
    Tendsto (fun s : ℂ => (1-s^4)^(4⁻¹:ℂ)) (𝓝 0) (𝓝 1) ∧
    Tendsto (fun w : ℂ => prefactor .low w⁻¹) (𝓝 0) (𝓝 1) := by
  have H := (high_root_factor_analytic (s:=0) (by simp)).continuousAt.tendsto
  have H' : Tendsto (fun s : ℂ => (1-s^4)^(4⁻¹:ℂ)) (𝓝 0) (𝓝 1) := by simpa using H
  exact ⟨H',by simpa only [prefactor,inv_inv] using H'⟩

end
end LinIsing.ISO
