import IsingCommon.UISDCEqualDescent
import IsingCommon.UISDCCompleteRealAngular
import IsingCommon.ISOSmallRoot
import IsingCommon.ISORawPair

/-! The literal isotropic complete coefficient in the two manuscript normalizations. -/
noncomputable section
namespace LinIsing.UISDC.EqualRatio
open Set MeasureTheory Targets
open scoped BigOperators

theorem common_root {E : ℂ} (hE : E∈ISO.slitEnergySet) (q : ℝ) :
    Angular.root (E-(Real.cos q:ℂ))=ISO.angleRoot E (q:ℂ) := by
  have h := ISO.diskRoot_spec (ISO.energy_angle_offSegment hE q)
  simpa only [ISO.angleRoot,←Complex.ofReal_cos] using Angular.root_of_decaying h.1 h.2

theorem common_pair (q r : ℝ) (u v : ℂ) :
    Angular.pair q r u v = ISO.pairSquared u v (ISO.anglePoint q) (ISO.anglePoint r) := by
  let z := ISO.anglePoint (q:ℂ)
  let w := ISO.anglePoint (r:ℂ)
  have he := ISO.sine_half_difference (q:ℂ) (r:ℂ)
  have hc : (Real.sin ((q-r)/2):ℂ) = Complex.sin (((q:ℂ)-(r:ℂ))/2) := by push_cast;rfl
  change 4*u*v*(Real.sin ((q-r)/2):ℂ)^2/(1-u*v)^2 = -(u*v)/(z*w)*((z-w)/(1-u*v))^2
  rw [hc]
  change 4*Complex.sin (((q:ℂ)-(r:ℂ))/2)^2= -(z-w)^2/(z*w) at he
  calc _=u*v*(4*Complex.sin (((q:ℂ)-(r:ℂ))/2)^2)/(1-u*v)^2 := by ring
       _=_ := by rw [he,div_pow];ring

theorem common_density {E : ℂ} (hE : E∈ISO.slitEnergySet) {d : ℕ}
    (x : Fin d→ℝ) :
    Angular.coefficientIntegrand d false (fun q=>E-(Real.cos q:ℂ)) x =
      ISO.bulkDensity .plus (fun i=>ISO.angleRoot E (ISO.constrainedAngles .plus x i))
        (fun i=>(ISO.constrainedAngles .plus x i:ℂ)) := by
  have hq : Angular.constrainedAngles 0 x=ISO.constrainedAngles .plus x := (RealLattice.section_eq x 0).symm
  unfold Angular.coefficientIntegrand ISO.bulkDensity ISO.actualPairs
  simp only [Angular.kernelSign,Angular.momentAngle,Bool.false_eq_true,ite_false,ISO.signValue,one_mul,hq]
  simp_rw [common_root hE,common_pair]
  rw [InteriorSite.pair_order]
  exact mul_right_comm _ _ _

theorem common_coefficient {E : ℂ} (hE : E∈ISO.slitEnergySet) (n : ℕ) :
    Angular.signedIsotropicCoefficient n false E=ISO.particleCoefficient .plus n E := by
  cases n with
  | zero => rfl
  | succ d =>
    unfold Angular.signedIsotropicCoefficient Angular.coefficient ISO.particleCoefficient ISO.haarFactor
    simp only [mul_zero,zero_div,Complex.exp_zero,one_div,Nat.add_sub_cancel]
    congr 1
    simp_rw [common_density hE]
    have hbox : ISO.angularCube d=Icc (fun _ : Fin d=>(-Real.pi)) (fun _=>Real.pi) := by
      ext q
      simp only [ISO.angularCube,mem_univ_pi,mem_Icc,Pi.le_def]
      exact forall_and
    rw [hbox]
    exact setIntegral_congr_set (Measure.univ_pi_Ioc_ae_eq_Icc (μ:=fun _ : Fin d=>(volume:Measure ℝ)))

theorem manuscript_coefficient {s : ℂ} (hs : s≠0) (hb : ‖s‖≠1) (n : ℕ) :
    isoCoefficient n s=ISO.particleCoefficient .plus n (s+s⁻¹) :=
  common_coefficient (ISO.energy_mem_slit hs hb) n

end LinIsing.UISDC.EqualRatio
