import IsingCommon.UISDCEqualCoefficient
import IsingCommon.ISOPhysicalSum

/-! UISDC 1385–1405 and 1432–1449. The sign changes the momentum
fiber as well as the transfer fraction. The integral has exactly the
N−1 independent-coordinate Haar measure of the long paper. -/

noncomputable section
namespace LinIsing.UISDC.EqualRatio
open Set MeasureTheory
open scoped BigOperators

def momentumCharacter (negative : Bool) : ISO.Sign :=
  if negative then .minus else .plus

theorem momentumCharacter_angle (negative : Bool) :
    ISO.signAngle (momentumCharacter negative) = Angular.momentAngle negative := by
  cases negative <;> rfl

theorem momentumCharacter_value (negative : Bool) :
    ISO.signValue (momentumCharacter negative) = Angular.kernelSign negative := by
  cases negative <;> rfl

theorem signed_common_density {E : ℂ} (hE : E ∈ ISO.slitEnergySet) {d : ℕ}
    (negative : Bool) (x : Fin d → ℝ) :
    Angular.coefficientIntegrand d negative (fun q => E - (Real.cos q : ℂ)) x =
      ISO.bulkDensity (momentumCharacter negative)
        (fun i => ISO.angleRoot E (ISO.constrainedAngles (momentumCharacter negative) x i))
        (fun i => (ISO.constrainedAngles (momentumCharacter negative) x i : ℂ)) := by
  have hq : Angular.constrainedAngles (Angular.momentAngle negative) x =
      ISO.constrainedAngles (momentumCharacter negative) x := by
    rw [← momentumCharacter_angle]
    exact (RealLattice.section_eq x _).symm
  unfold Angular.coefficientIntegrand ISO.bulkDensity ISO.actualPairs
  simp only [hq, momentumCharacter_value]
  simp_rw [common_root hE, common_pair]
  rw [InteriorSite.pair_order]
  exact mul_right_comm _ _ _

theorem signed_common_coefficient {E : ℂ} (hE : E ∈ ISO.slitEnergySet)
    (n : ℕ) (negative : Bool) :
    Angular.signedIsotropicCoefficient n negative E =
      ISO.particleCoefficient (momentumCharacter negative) n E := by
  cases n with
  | zero => rfl
  | succ d =>
    unfold Angular.signedIsotropicCoefficient Angular.coefficient ISO.particleCoefficient
      ISO.haarFactor
    simp only [mul_zero, zero_div, Complex.exp_zero, one_div, Nat.add_sub_cancel]
    congr 1
    simp_rw [signed_common_density hE]
    have hc : ISO.angularCube d = Icc (fun _ : Fin d => -Real.pi) (fun _ => Real.pi) := by
      ext q
      simp only [ISO.angularCube, mem_univ_pi, mem_Icc, Pi.le_def]
      exact forall_and
    rw [hc]
    exact setIntegral_congr_set
      (Measure.univ_pi_Ioc_ae_eq_Icc (μ := fun _ : Fin d => (volume : Measure ℝ)))

theorem signed_fourier_lattice {E : ℂ} (hE : E ∈ ISO.slitEnergySet)
    {n : ℕ} (hn : 0 < n) (negative : Bool) :
    HasSum (fun v : ISO.Site => Angular.kernelSign negative ^ (v.1 + v.2) *
      ISO.siteCoefficient n v.1.natAbs v.2 E) (Angular.signedIsotropicCoefficient n negative E) := by
  rw [signed_common_coefficient hE]
  simpa only [momentumCharacter_value] using
    ISO.actual_particle_site_sum n hn (momentumCharacter negative) hE

end LinIsing.UISDC.EqualRatio
