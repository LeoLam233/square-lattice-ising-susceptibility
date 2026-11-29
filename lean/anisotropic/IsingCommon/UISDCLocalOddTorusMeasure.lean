import IsingCommon.UISDCLocalOddIntegrals
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! The normalized particle integral reads the original half-open cube.
Measurability follows also across the seams by using unwrapped angles. -/
namespace LinIsing.UISDC.Negative
noncomputable section
open Set Filter Complex Metric MeasureTheory BoundaryJets.Tails
open scoped Topology BigOperators

theorem constrained_coordinate_continuous (d : ℕ) (i : Fin (d+1)) :
    Continuous (fun x : Fin d→ℝ => Angular.constrainedAngles 0 x i) := by
  cases i using Fin.lastCases with
  | last => simpa [Angular.constrainedAngles] using (show Continuous (fun x : Fin d→ℝ => -(∑ i,x i)) from (continuous_finsetSum Finset.univ (fun i _ => continuous_apply i)).neg)
  | cast j => simpa [Angular.constrainedAngles] using (continuous_apply j : Continuous (fun x : Fin d→ℝ => x j))

theorem measurable_arcoshLift : Measurable arcoshLift := by
  have hs : Measurable (fun z : ℂ => z^(2⁻¹:ℂ)) := by
    simp only [Complex.cpow_def,inv_eq_zero,OfNat.ofNat_ne_zero,ite_false]
    exact Measurable.ite (measurableSet_singleton (0:ℂ)) measurable_const (Complex.measurable_exp.comp (Complex.measurable_log.mul measurable_const))
  have hu : Measurable ISO.upperRoot := measurable_id.sub (measurable_const.mul (hs.comp (measurable_const.sub (measurable_id.pow_const 2))))
  exact (Complex.measurable_log.comp hu).neg

theorem physical_torus_measurable {s : ℕ} (F : Family s) (η : Fin s→ℂ) (t : ℂ) (d : ℕ) :
    Measurable (fun x : Fin d→ℝ => oddTorusDensity F η t x) := by
  let B := fun z : ℂ => F.chart z η
  let q := fun i : Fin (d+1) => fun x : Fin d→ℝ => ((Angular.constrainedAngles 0 x i-Real.pi:ℝ):ℂ)
  let g := fun i x => edgeDispersion (phase F) B t (q i x)
  have hq (i) : Measurable (q i) := Complex.measurable_ofReal.comp ((constrained_coordinate_continuous d i).measurable.sub measurable_const)
  have hg (i) : Measurable (g i) := measurable_arcoshLift.comp
    (measurable_const.add (measurable_const.mul (measurable_const.add (Complex.continuous_cos.measurable.comp (hq i)))))
  have hsum : Measurable (fun x => ∑ i,g i x) := Finset.measurable_sum Finset.univ (fun i _ => hg i)
  have he := Complex.measurable_exp.comp hsum.neg
  have h₁ : Measurable (fun x => ∏ i,(sinh (g i x))⁻¹) :=
    Finset.measurable_prod Finset.univ (fun i _ => (Complex.continuous_sinh.measurable.comp (hg i)).inv)
  have h₂ (i j : Fin (d+1)) : Measurable (fun x => sin ((q i x-q j x)/2)^2/sinh ((g i x+g j x)/2)^2) :=
    ((Complex.continuous_sin.measurable.comp (((hq i).sub (hq j)).div_const (2:ℂ))).pow_const 2).div
      ((Complex.continuous_sinh.measurable.comp (((hg i).add (hg j)).div_const (2:ℂ))).pow_const 2)
  simp_rw [odd_torus_without_shorts]
  exact ((measurable_const.add he).div (measurable_const.sub he)).mul
    ((measurable_const.mul h₁).mul (Finset.measurable_prod (IsingBulk.AnisoF002.Isotropic.indexPairs (d+1)) (fun e _ => h₂ e.1 e.2)))

theorem angular_cube_volume (d : ℕ) :
    (volume.restrict (fundamentalCube d)).real univ=(2*Real.pi)^d := by
  change ((volume.restrict (fundamentalCube d)) univ).toReal=_
  rw [Measure.restrict_apply_univ]
  have h : (fun _ : Fin d => -Real.pi)≤(fun _ : Fin d => Real.pi) := fun _ => by linarith only [Real.pi_pos]
  simpa only [fundamentalCube,sub_neg_eq_add,←two_mul,Finset.prod_const,Finset.card_univ,Fintype.card_fin] using Real.volume_pi_Ioc_toReal h

end
end LinIsing.UISDC.Negative
