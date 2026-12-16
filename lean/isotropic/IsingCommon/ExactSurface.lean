import IsingCommon.ExactConstants
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! Fix the Euclidean surface-normalization in the statement of Proposition 6.
The Jacobian is computed by testing the two Haar measures against the
ordinary Gaussian; in particular no implicit normalization choice remains. -/
namespace LinIsing.ISO.Sharp
noncomputable section
open Set MeasureTheory MeasureTheory.Measure
open BoundaryJets.Appendix IsingBulk.AnisoF002.NegativeHT.Angular
open scoped BigOperators Real
variable {m : ℕ}

theorem ordinary_mass (m : ℕ) :
    (∫ v : constrainedPlane m,Real.exp (-‖v‖^2)) = Real.sqrt π ^ m := by
  let e := stdOrthonormalBasis ℝ (constrainedPlane m)
  let k := Module.finrank ℝ (constrainedPlane m)
  let f := fun z : Fin k → ℝ => Real.exp (-∑ i,z i^2)
  have b : ∀ v : constrainedPlane m, Real.exp (-‖v‖^2) =
      f ((MeasurableEquiv.toLp 2 (Fin k → ℝ)).symm (e.measurableEquiv v)) := by
    intro v
    rw [← e.repr.norm_map v,EuclideanSpace.real_norm_sq_eq]
    rfl
  simp_rw [b]
  have he := ((EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp
    (Fin k)).comp e.measurePreserving_measurableEquiv).integral_comp
      ((MeasurableEquiv.toLp 2 (Fin k → ℝ)).symm.measurableEmbedding.comp
        e.measurableEquiv.measurableEmbedding) f
  exact he.trans ((gaussian_integral_plain k).trans (by rw [show k=m from constrained_finrank m]))

theorem independent_mass (m : ℕ) :
    (∫ v : constrainedPlane m,Real.exp (-‖v‖^2) ∂independentMeasure m) =
      Real.sqrt π ^ m / Real.sqrt ((m+1:ℕ):ℝ) := by
  have a := partial_gaussian_period m 0 (Nat.zero_le _)
  simpa [partialGaussianWeight,partialPlaneVandermonde,retainedVandermonde,
    IsingBulk.AnisoF002.RegularTail.vandermondeSquared,IsingBulk.AnisoF002.Isotropic.indexPairs,
    partialGaussianConstant,partialMehtaProduct] using a

theorem independent_eq (m : ℕ) :
    independentMeasure m = ENNReal.ofReal (Real.sqrt ((m+1:ℕ):ℝ))⁻¹ •
      (volume : Measure (constrainedPlane m)) := by
  let b := stdOrthonormalBasis ℝ (constrainedPlane m)
  let c := independentMeasure m b.toBasis.parallelepiped
  have h : independentMeasure m = c • (volume : Measure (constrainedPlane m)) := by
    rw [←b.addHaar_eq_volume,Module.Basis.addHaar_def]
    exact addHaarMeasure_unique _ b.toBasis.parallelepiped
  have h0 : c ≠ ⊤ := b.toBasis.parallelepiped.isCompact.measure_ne_top
  have a := independent_mass m
  rw [h,integral_smul_measure,smul_eq_mul,ordinary_mass] at a
  have hc : c.toReal = (Real.sqrt ((m+1:ℕ):ℝ))⁻¹ := by
    apply mul_right_cancel₀ (show Real.sqrt π ^ m ≠0 by positivity)
    rw [a,div_eq_mul_inv,mul_comm]
  rw [← hc,ENNReal.ofReal_toReal h0,h]

theorem surface_normalization (m : ℕ) :
    J (m+1) = (Real.sqrt ((m+1:ℕ):ℝ))⁻¹ *
      ∫ θ,angularWeight θ ∂(volume : Measure (constrainedPlane m)).toSphere := by
  let c := ENNReal.ofReal (Real.sqrt ((m+1:ℕ):ℝ))⁻¹
  have h : angularSurface m = c • (volume : Measure (constrainedPlane m)).toSphere := by
    ext s hs
    rw [angularSurface,toSphere_apply' _ hs,Measure.smul_apply,toSphere_apply' _ hs,
      independent_eq,Measure.smul_apply,smul_eq_mul,smul_eq_mul,mul_left_comm]
  change (∫ θ,angularWeight θ ∂angularSurface m) = _
  rw [h,integral_smul_measure,smul_eq_mul]
  exact congrArg (· * _) (ENNReal.toReal_ofReal (by positivity))

end
end LinIsing.ISO.Sharp
