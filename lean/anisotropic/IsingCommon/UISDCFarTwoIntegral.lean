import IsingCommon.UISDCFarTwoScalar
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Evaluate the original constrained two-angle Haar integral on the independent interval. -/
namespace LinIsing.UISDC.EqualRatio
noncomputable section
open Set Filter Asymptotics MeasureTheory Complex Targets
open scoped Topology BigOperators
set_option maxHeartbeats 750000
set_option backward.isDefEq.respectTransparency false

theorem far_two_density {ζ : ℂ} (hζ : 1<‖ζ‖) (x : Fin 1→ℝ) :
    Angular.coefficientIntegrand 1 false (fun q=>ISO.energy ζ-(Real.cos q:ℂ)) x =
      (ζ⁻¹)^4*((Real.sin (x 0):ℂ)^2*twoParticleFactor ζ (x 0)) := by
  let q:=x 0
  have hq : Angular.constrainedAngles (Angular.momentAngle false) x=![q,-q] := by
    ext i
    fin_cases i
    · rfl
    · change 0-(∑ i,x i) = -x 0
      simp
  have hz:=norm_pos_iff.mp (zero_lt_one.trans hζ)
  have hu:=common_root (ISO.energy_mem_slit hz hζ.ne') q
  have hv : Angular.root (ISO.energy ζ-(Real.cos (-q):ℂ))=ISO.angleRoot (ISO.energy ζ) q := by simpa using hu
  unfold Angular.coefficientIntegrand
  rw [hq]
  dsimp only
  change ((1+1*(∏ i : Fin 2,Angular.root (ISO.energy ζ-(Real.cos (![q,-q] i):ℂ)))) /
    (1-1*(∏ i : Fin 2,Angular.root (ISO.energy ζ-(Real.cos (![q,-q] i):ℂ))))) *
     (∏ i : Fin 2, Angular.oneBody (Angular.root (ISO.energy ζ-(Real.cos (![q,-q] i):ℂ)))) *
     (∏ i : Fin 2, ∏ j∈Finset.univ.filter (i<·),Angular.pair (![q,-q] i) (![q,-q] j)
       (Angular.root (ISO.energy ζ-(Real.cos (![q,-q] i):ℂ))) (Angular.root (ISO.energy ζ-(Real.cos (![q,-q] j):ℂ))))=_
  simp only [Fin.prod_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,Finset.prod_filter]
  norm_num only [Fin.zero_lt_one,lt_self_iff_false,Fin.not_lt_zero,ite_false,ite_true,mul_one]
  simp only [hu,hv,one_mul,Angular.pair,Angular.oneBody,sub_neg_eq_add,twoParticleFactor,scaledIsotropicRoot,q]
  rw [show (x 0+x 0)/2=x 0 by ring]
  simp only [←pow_two,div_eq_mul_inv,←inv_pow]
  field_simp [hz];ring

theorem far_two_integral {ζ : ℂ} (hζ : 1<‖ζ‖) :
    isoCoefficient 2 ζ=(ζ⁻¹)^4/(4*(Real.pi:ℂ))*
      ∫ q : ℝ in -Real.pi..Real.pi,(Real.sin q:ℂ)^2*twoParticleFactor ζ q := by
  let f:=fun q : ℝ=>(Real.sin q:ℂ)^2*twoParticleFactor ζ q
  let e:=MeasurableEquiv.funUnique (Fin 1) ℝ
  have hset : (Set.pi univ (fun _ : Fin 1=>Ioc (-Real.pi) Real.pi))=e ⁻¹' Ioc (-Real.pi) Real.pi := by
    ext x
    change (∀ i∈(univ:Set (Fin 1)),x i∈Ioc (-Real.pi) Real.pi) ↔ x 0∈Ioc (-Real.pi) Real.pi
    simp only [mem_univ,Unique.forall_iff]
    rfl
  have hI := (volume_preserving_funUnique (Fin 1) ℝ).setIntegral_preimage_emb e.measurableEmbedding f (Ioc (-Real.pi) Real.pi)
  have h : (∫ x in Set.pi univ (fun _ : Fin 1=>Ioc (-Real.pi) Real.pi),f (x 0))=
      ∫ q : ℝ in -Real.pi..Real.pi,f q := by
    rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),hset]
    exact hI
  unfold isoCoefficient Angular.signedIsotropicCoefficient Angular.coefficient
  change _ * (∫ x in Set.pi univ (fun _ : Fin 1=>Ioc (-Real.pi) Real.pi),
    Angular.coefficientIntegrand 1 false (fun q=>ISO.energy ζ-(Real.cos q:ℂ)) x)=_
  simp_rw [far_two_density hζ]
  rw [MeasureTheory.integral_const_mul]
  change _ * ((ζ⁻¹)^4* ∫ x in Set.pi univ (fun _ : Fin 1=>Ioc (-Real.pi) Real.pi),f (x 0))=_
  rw [h]
  norm_num [Nat.factorial,f]
  ring

theorem far_root_real_continuous {ζ : ℂ} (hζ : 1<‖ζ‖) :
    Continuous (fun q : ℝ=>ISO.angleRoot (ISO.energy ζ) q) :=
  continuous_iff_continuousAt.mpr (fun q=>(ISO.physical_root_angle_analytic
    (ISO.energy_mem_slit (norm_pos_iff.mp (zero_lt_one.trans hζ)) hζ.ne') q).continuousAt.comp
      Complex.continuous_ofReal.continuousAt)

theorem twoParticleFactor_continuous {ζ : ℂ} (hζ : 1<‖ζ‖) : Continuous (twoParticleFactor ζ) := by
  have hu:=far_root_real_continuous hζ
  have hd (q : ℝ) : 1-ISO.angleRoot (ISO.energy ζ) q^2≠0 := by
    have hc:=ISO.diskRoot_spec (ISO.energy_angle_offSegment
      (ISO.energy_mem_slit (norm_pos_iff.mp (zero_lt_one.trans hζ)) hζ.ne') q)
    have h : ‖ISO.angleRoot (ISO.energy ζ) q‖<1 := by simpa only [ISO.angleRoot,←Complex.ofReal_cos] using hc.2
    exact sub_ne_zero.mpr (fun eq=>by
      have hh:=congrArg norm eq;rw [norm_one,norm_pow] at hh;nlinarith [norm_nonneg (ISO.angleRoot (ISO.energy ζ) q)])
  exact (continuous_const.mul ((continuous_const.mul hu).pow 4)).mul
    ((continuous_const.add (hu.pow 2)).div ((continuous_const.sub (hu.pow 2)).pow 5)
      fun q=>pow_ne_zero 5 (hd q))

end
end LinIsing.UISDC.EqualRatio
