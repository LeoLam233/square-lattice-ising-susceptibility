import IsingCommon.UISDCLocalShortestMomentum
import IsingCommon.UISDCLocalSimplePole
import IsingCommon.UISDCLocalTransferAnalytic
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-! The particle germ is an integral of its normalized physical weight
and coth factor over exactly the original constrained angular cube.
Shortest representatives preserve the full squared pair numerator. -/
namespace LinIsing.UISDC.Negative
noncomputable section
open Set Filter Complex Metric MeasureTheory BoundaryJets.Tails
open scoped Topology BigOperators

theorem short_cos (x : ℝ) : cos ((transferShortAngle x:ℝ):ℂ)=cos (x:ℂ) := by
  rw [←Complex.ofReal_cos,←Complex.ofReal_cos,transferShortAngle_formula,Real.cos_sub_int_mul_two_pi]

theorem short_pair_cos (x y : ℝ) :
    cos (((transferShortAngle x:ℝ):ℂ)-((transferShortAngle y:ℝ):ℂ))=cos ((x:ℂ)-(y:ℂ)) := by
  let k := fun t => toIocDiv Real.two_pi_pos (-Real.pi) t
  rw [←ofReal_sub,←ofReal_sub,←ofReal_cos,←ofReal_cos]
  congr 1
  have he : transferShortAngle x-transferShortAngle y=(x-y)-((k x-k y:ℤ):ℝ)*(2*Real.pi) := by
    rw [transferShortAngle_formula,transferShortAngle_formula,Int.cast_sub]
    dsimp only [k]
    ring
  rw [he,Real.cos_sub_int_mul_two_pi]

theorem short_pair_sine (x y : ℝ) :
    sin ((((transferShortAngle x:ℝ):ℂ)-((transferShortAngle y:ℝ):ℂ))/2)^2=sin (((x:ℂ)-(y:ℂ))/2)^2 := by
  let a := ((transferShortAngle x:ℝ):ℂ)-((transferShortAngle y:ℝ):ℂ)
  let b := (x:ℂ)-(y:ℂ)
  have ha := Complex.cos_two_mul_eq_one_sub (a/2)
  have hb := Complex.cos_two_mul_eq_one_sub (b/2)
  rw [show 2*(a/2)=a by ring] at ha
  rw [show 2*(b/2)=b by ring] at hb
  have he : cos a=cos b := short_pair_cos _ _
  change sin (a/2)^2=sin (b/2)^2
  linear_combination (ha-hb-he)/2

theorem short_dispersion (φ : ℝ) (B : ℂ→ℂ) (t : ℂ) (x : ℝ) :
    edgeDispersion φ B t ((transferShortAngle x:ℝ):ℂ)=edgeDispersion φ B t (x:ℂ) := by
  simp only [edgeDispersion,edgeSpectral,short_cos]

def oddTorusDensity {s d : ℕ} (F : Family s) (η : Fin s→ℂ) (t : ℂ) (x : Fin d→ℝ) : ℂ :=
  let B := fun z => F.chart z η
  let q := fun i => (physicalShortDisplacements x i:ℂ)
  let G := fun z => edgeGamma (phase F) B z q
  let H := fun z => edgeWeight (phase F) B (chosenLog F.logSheet (B z)) z q
  cothWeight G H t

def oddTorusTerm {s : ℕ} (F : Family s) (η : Fin s→ℂ) (d : ℕ) (t : ℂ) : ℂ :=
  ∫ x in fundamentalCube d,oddTorusDensity F η t x

theorem odd_torus_without_shorts {s d : ℕ} (F : Family s) (η : Fin s→ℂ) (t : ℂ) (x : Fin d→ℝ) :
    oddTorusDensity F η t x =
      let q := fun i : Fin (d+1) => ((Angular.constrainedAngles 0 x i-Real.pi:ℝ):ℂ)
      let B := fun z => F.chart z η
      cothWeight (fun z => edgeGamma (phase F) B z q)
        (fun z => edgeWeight (phase F) B (chosenLog F.logSheet (B z)) z q) t := by
  simp only [oddTorusDensity,physicalShortDisplacements,cothWeight,edgeGamma,edgeWeight,short_dispersion,short_pair_sine]

theorem actual_odd_torus_term {s : ℕ} (F : Family s) (η : Fin s→ℂ) (d : ℕ) {t : ℂ}
    (hI : 0<(F.chart t η*t).im) (hB : (F.chart t η).im<0) :
    Angular.negativeCoefficient (d+1) (phase F) (fun z => F.chart z η)
      (fun z => chosenLog F.logSheet (F.chart z η)) t=oddTorusTerm F η d t := by
  let B := fun z : ℂ => F.chart z η
  let l := chosenLog F.logSheet (B t)
  let W := fun r : ℝ => ((Real.cos (phase F):ℂ)+B t*t)+B t*(Angular.kernelSign true-(Real.cos r:ℂ))
  change particleNormalization (d+1) l*(∫ x in fundamentalCube d,Angular.coefficientIntegrand d false W x)=_
  rw [←integral_const_mul]
  apply setIntegral_congr_fun (BoundaryJets.Tails.fundamentalCube_measurable d)
  intro x _
  rw [odd_torus_without_shorts]
  exact complete_integrand_eq_weight d (phase F) B l hI hB x

end
end LinIsing.UISDC.Negative
