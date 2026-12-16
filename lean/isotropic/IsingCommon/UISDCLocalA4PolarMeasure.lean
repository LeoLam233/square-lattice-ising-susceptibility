import IsingCommon.UISDCLocalManuscriptTransfer
import IsingCommon.UISDCLocalManuscriptPeriods
import IsingCommon.UISDCLocalFactoredCollision
import IsingCommon.UISDCLocalSphereDescent
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Asymptotics.Ring
import Mathlib.Analysis.Calculus.Deriv.AffineMap
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.SqrtDeriv
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.RCLike.Sqrt
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Tactic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination

/-! Original-route support for the local collision period. The declaration-level source ranges and roles are recorded in a4-reuse-declarations.tsv. -/

namespace IsingBulk.AnisoF002.RegularTail
open scoped BigOperators
open IsingBulk.AnisoF002.Isotropic

theorem vandermondeSquared_nonneg {m : ℕ} (q : Fin m → ℝ) :
    0 ≤ vandermondeSquared q := by
  exact Finset.prod_nonneg (fun ij _ => sq_nonneg (q ij.1 - q ij.2))

end IsingBulk.AnisoF002.RegularTail


namespace IsingBulk.AnisoF002.NegativeHT.Angular
noncomputable section
open MeasureTheory Set
open scoped BigOperators ENNReal

theorem planeVandermonde_nonneg {d : ℕ} (v : constrainedPlane d) :
    0 ≤ planeVandermonde v := RegularTail.vandermondeSquared_nonneg _

theorem continuous_planeVandermonde (d : ℕ) :
    Continuous (planeVandermonde : constrainedPlane d → ℝ) := by
  unfold planeVandermonde RegularTail.vandermondeSquared
  fun_prop

theorem planeVandermonde_scaling {d : ℕ} (v : constrainedPlane d) (r : ℝ) :
    planeVandermonde (r • v) = r ^ (2 * (d + 1).choose 2) * planeVandermonde v := by
  exact RegularTail.vandermonde_scaling _ r

end
end IsingBulk.AnisoF002.NegativeHT.Angular


namespace IsingBulk.AnisoF002.NegativeHT.Angular
noncomputable section
open MeasureTheory Set
open scoped BigOperators ENNReal

instance angularSphere_compactSpace (d : ℕ) : CompactSpace (AngularSphere d) :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : constrainedPlane d) 1)

def angularWeight {d : ℕ} (θ : AngularSphere d) : ℝ := planeVandermonde θ.val

theorem continuous_angularWeight (d : ℕ) :
    Continuous (angularWeight : AngularSphere d → ℝ) :=
  (continuous_planeVandermonde d).comp continuous_subtype_val

theorem angularWeight_nonneg {d : ℕ} (θ : AngularSphere d) : 0 ≤ angularWeight θ :=
  planeVandermonde_nonneg θ.val

theorem exists_angularWeight_pos {d : ℕ} (hd : 0 < d) :
    ∃ θ : AngularSphere d, 0 < angularWeight θ := by
  obtain ⟨v, hv, hpos⟩ := exists_planeVandermonde_pos hd
  have hnorm : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let θ : AngularSphere d := ⟨‖v‖⁻¹ • v, by
    rw [Metric.mem_sphere, dist_zero_right]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ hnorm.ne']⟩
  refine ⟨θ, ?_⟩
  change 0 < planeVandermonde (‖v‖⁻¹ • v)
  rw [planeVandermonde_scaling]
  exact mul_pos (pow_pos (inv_pos.mpr hnorm) _) hpos

instance angularSurface_isOpenPos (d : ℕ) : (angularSurface d).IsOpenPosMeasure := by
  unfold angularSurface
  infer_instance

theorem angularWeight_integrable (d : ℕ) :
    Integrable (angularWeight : AngularSphere d → ℝ) (angularSurface d) :=
  (continuous_angularWeight d).integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact

def angularWeighted (d : ℕ) : Measure (AngularSphere d) :=
  (angularSurface d).withDensity (fun θ => ENNReal.ofReal (angularWeight θ))

instance angularWeighted_isFinite (d : ℕ) : IsFiniteMeasure (angularWeighted d) :=
  isFiniteMeasure_withDensity_ofReal (angularWeight_integrable d).hasFiniteIntegral

theorem angularWeighted_mass_pos {d : ℕ} (hd : 0 < d) :
    0 < angularWeighted d univ := by
  obtain ⟨θ, hθ⟩ := exists_angularWeight_pos hd
  have hI : 0 < ∫ θ, angularWeight θ ∂angularSurface d :=
    integral_pos_of_integrable_nonneg_nonzero (continuous_angularWeight d)
      (angularWeight_integrable d) angularWeight_nonneg hθ.ne'
  rw [angularWeighted, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (angularWeight_integrable d)
      (Filter.Eventually.of_forall angularWeight_nonneg)]
  exact ENNReal.ofReal_pos.mpr hI

/-- The actual constrained angular law; its normalization is proved below. -/
def angularLaw (d : ℕ) : Measure (AngularSphere d) :=
  (angularWeighted d univ)⁻¹ • angularWeighted d

theorem angularLaw_isProbability {d : ℕ} (hd : 0 < d) :
    IsProbabilityMeasure (angularLaw d) := by
  refine ⟨?_⟩
  rw [angularLaw, Measure.smul_apply, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (angularWeighted_mass_pos hd).ne' (measure_ne_top _ _)

end
end IsingBulk.AnisoF002.NegativeHT.Angular


namespace IsingBulk.AnisoF002.NegativeHT.Angular
noncomputable section
open MeasureTheory Set
open scoped ENNReal

theorem measurableEquiv_map_withDensity_comp
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (e : X ≃ᵐ Y) (μ : Measure X) (f : Y → ℝ≥0∞) (hf : Measurable f) :
    (μ.withDensity (fun x => f (e x))).map e = (μ.map e).withDensity f := by
  ext s hs
  rw [e.measurableEmbedding.map_apply, withDensity_apply _ (e.measurable hs),
    withDensity_apply _ hs, setLIntegral_map hs hf e.measurable]

theorem subtype_comap_withDensity
    {X : Type*} [MeasurableSpace X] (μ : Measure X) (s : Set X)
    (hs : MeasurableSet s) (f : X → ℝ≥0∞) :
    (μ.withDensity f).comap (Subtype.val : s → X) =
      (μ.comap (Subtype.val : s → X)).withDensity (fun x => f x.val) := by
  ext t ht
  rw [(MeasurableEmbedding.subtype_coe hs).comap_apply,
    withDensity_apply _ ((MeasurableEmbedding.subtype_coe hs).measurableSet_image.mpr ht),
    withDensity_apply _ ht, setLIntegral_subtype hs t f]

def gaussianWeight {d : ℕ} (v : constrainedPlane d) : ℝ :=
  Real.exp (-‖v‖ ^ 2) * planeVandermonde v

theorem gaussianWeight_nonneg {d : ℕ} (v : constrainedPlane d) :
    0 ≤ gaussianWeight v := mul_nonneg (Real.exp_nonneg _) (planeVandermonde_nonneg v)

theorem continuous_gaussianWeight (d : ℕ) :
    Continuous (gaussianWeight : constrainedPlane d → ℝ) :=
  (Real.continuous_exp.comp (continuous_norm.pow 2).neg).mul (continuous_planeVandermonde d)

/-- The literal constrained Gaussian weight from F002, on `dv_1 ... dv_d`. -/
def gaussianMeasure (d : ℕ) : Measure (constrainedPlane d) :=
  (independentMeasure d).withDensity (fun v => ENNReal.ofReal (gaussianWeight v))

def radialWeight (d : ℕ) (r : Ioi (0 : ℝ)) : ℝ :=
  Real.exp (-r.val ^ 2) * r.val ^ (2 * (d + 1).choose 2)

theorem continuous_radialWeight (d : ℕ) : Continuous (radialWeight d) := by
  unfold radialWeight
  fun_prop

def radialWeighted (d : ℕ) : Measure (Ioi (0 : ℝ)) :=
  (Measure.volumeIoiPow (d - 1)).withDensity (fun r => ENNReal.ofReal (radialWeight d r))

theorem gaussianWeight_smul_angular {d : ℕ} (θ : AngularSphere d)
    (r : Ioi (0 : ℝ)) :
    gaussianWeight (r.val • θ.val) = angularWeight θ * radialWeight d r := by
  have hθ : ‖θ.val‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using θ.property
  rw [gaussianWeight, norm_smul, Real.norm_of_nonneg r.property.le, hθ, mul_one,
    planeVandermonde_scaling]
  dsimp [angularWeight, radialWeight]
  ring

/-- Exact unnormalized radius/angle factorization of the physical Gaussian measure. -/
theorem gaussian_polar_measurePreserving (d : ℕ) :
    MeasurePreserving (homeomorphUnitSphereProd (constrainedPlane d))
      ((gaussianMeasure d).comap
        (Subtype.val : ({0}ᶜ : Set (constrainedPlane d)) → constrainedPlane d))
      ((angularWeighted d).prod (radialWeighted d)) := by
  let e := (homeomorphUnitSphereProd (constrainedPlane d)).toMeasurableEquiv
  let f : AngularSphere d × Ioi (0 : ℝ) → ℝ≥0∞ := fun a =>
    ENNReal.ofReal (angularWeight a.1) * ENNReal.ofReal (radialWeight d a.2)
  have hf : Measurable f :=
    ((continuous_angularWeight d).measurable.comp measurable_fst).ennreal_ofReal.mul
      ((continuous_radialWeight d).measurable.comp measurable_snd).ennreal_ofReal
  have hweight : (fun v : ({0}ᶜ : Set (constrainedPlane d)) =>
      ENNReal.ofReal (gaussianWeight v.val)) = fun v => f (e v) := by
    funext v
    have hv : gaussianWeight v.val =
        angularWeight (e v).1 * radialWeight d (e v).2 := by
      have he := (homeomorphUnitSphereProd (constrainedPlane d)).symm_apply_apply v
      have hh := gaussianWeight_smul_angular (e v).1 (e v).2
      have hrec : (e v).2.val • (e v).1.val = v.val :=
        congrArg Subtype.val he
      rw [hrec] at hh
      exact hh
    rw [hv, ENNReal.ofReal_mul (angularWeight_nonneg _)]
  refine ⟨e.measurable, ?_⟩
  change Measure.map e _ = _
  rw [gaussianMeasure, subtype_comap_withDensity _ _ (measurableSet_singleton _).compl,
    hweight, measurableEquiv_map_withDensity_comp e _ f hf]
  have hp := (independentMeasure d).measurePreserving_homeomorphUnitSphereProd
  have hmap : (Measure.comap Subtype.val (independentMeasure d)).map e =
      (angularSurface d).prod (Measure.volumeIoiPow (d - 1)) := by
    simpa only [e, angularSurface, Homeomorph.toMeasurableEquiv_coe,
      constrained_finrank] using hp.map_eq
  rw [hmap]
  exact (prod_withDensity (continuous_angularWeight d).measurable.ennreal_ofReal
    (continuous_radialWeight d).measurable.ennreal_ofReal).symm

end
end IsingBulk.AnisoF002.NegativeHT.Angular


namespace IsingBulk.AnisoF002.NegativeHT.Angular
noncomputable section
open MeasureTheory Set
open scoped ENNReal

def radialPower (d : ℕ) : ℕ := d - 1 + 2 * (d + 1).choose 2

def positiveLebesgue : Measure (Ioi (0 : ℝ)) :=
  volume.comap (Subtype.val : Ioi (0 : ℝ) → ℝ)

instance positiveLebesgue_isOpenPos : positiveLebesgue.IsOpenPosMeasure :=
  Measure.IsOpenPosMeasure.comap volume (isOpen_Ioi.isOpenEmbedding_subtypeVal)

def radialLebesgueWeight (d : ℕ) (r : Ioi (0 : ℝ)) : ℝ :=
  r.val ^ radialPower d * Real.exp (-r.val ^ 2)

theorem radialLebesgueWeight_pos (d : ℕ) (r : Ioi (0 : ℝ)) :
    0 < radialLebesgueWeight d r :=
  mul_pos (pow_pos r.property _) (Real.exp_pos _)

theorem continuous_radialLebesgueWeight (d : ℕ) : Continuous (radialLebesgueWeight d) := by
  unfold radialLebesgueWeight
  fun_prop

theorem radialWeighted_eq_Lebesgue_density (d : ℕ) :
    radialWeighted d = positiveLebesgue.withDensity
      (fun r => ENNReal.ofReal (radialLebesgueWeight d r)) := by
  unfold radialWeighted Measure.volumeIoiPow
  rw [← withDensity_mul _ (by fun_prop) (continuous_radialWeight d).measurable.ennreal_ofReal]
  congr 1
  funext r
  change ENNReal.ofReal (r.val ^ (d - 1)) * ENNReal.ofReal (radialWeight d r) = _
  rw [← ENNReal.ofReal_mul (pow_nonneg r.property.le _)]
  congr 1
  dsimp [radialWeight, radialLebesgueWeight, radialPower]
  rw [pow_add]
  ring

theorem radialLebesgueWeight_integrable (d : ℕ) :
    Integrable (radialLebesgueWeight d) positiveLebesgue := by
  have h : IntegrableOn (fun x : ℝ => x ^ radialPower d * Real.exp (-x ^ 2)) (Ioi 0) := by
    simpa only [Real.rpow_natCast, neg_mul, one_mul] using
      (integrableOn_rpow_mul_exp_neg_mul_sq (b := 1) zero_lt_one
        (s := (radialPower d : ℝ)) (by have h := Nat.cast_nonneg (α := ℝ) (radialPower d); linarith))
  exact (integrableOn_iff_comap_subtypeVal measurableSet_Ioi).mp h

instance radialWeighted_isFinite (d : ℕ) : IsFiniteMeasure (radialWeighted d) := by
  rw [radialWeighted_eq_Lebesgue_density]
  exact isFiniteMeasure_withDensity_ofReal (radialLebesgueWeight_integrable d).hasFiniteIntegral

theorem radialWeighted_mass_pos (d : ℕ) : 0 < radialWeighted d univ := by
  have hI : 0 < ∫ r, radialLebesgueWeight d r ∂positiveLebesgue :=
    integral_pos_of_integrable_nonneg_nonzero (continuous_radialLebesgueWeight d)
      (radialLebesgueWeight_integrable d) (fun r => (radialLebesgueWeight_pos d r).le)
      (radialLebesgueWeight_pos d ⟨1, by norm_num⟩).ne'
  rw [radialWeighted_eq_Lebesgue_density, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, ← ofReal_integral_eq_lintegral_ofReal
      (radialLebesgueWeight_integrable d)
      (Filter.Eventually.of_forall (fun r => (radialLebesgueWeight_pos d r).le))]
  exact ENNReal.ofReal_pos.mpr hI

def radialLaw (d : ℕ) : Measure (Ioi (0 : ℝ)) :=
  (radialWeighted d univ)⁻¹ • radialWeighted d

instance radialLaw_isProbability (d : ℕ) : IsProbabilityMeasure (radialLaw d) := by
  refine ⟨?_⟩
  rw [radialLaw, Measure.smul_apply, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (radialWeighted_mass_pos d).ne' (measure_ne_top _ _)

theorem gaussianMeasure_mass_factorization {d : ℕ} (hd : 0 < d) :
    gaussianMeasure d univ = angularWeighted d univ * radialWeighted d univ := by
  obtain ⟨v, hv, _⟩ := exists_planeVandermonde_pos hd
  let : Nontrivial (constrainedPlane d) := ⟨⟨v, 0, hv⟩⟩
  have hzero : gaussianMeasure d {0} = 0 :=
    withDensity_absolutelyContinuous _ _ (measure_singleton 0)
  have hp := gaussian_polar_measurePreserving d
  have hh := congrArg (fun μ : Measure (AngularSphere d × Ioi (0 : ℝ)) => μ univ) hp.map_eq
  rw [Measure.map_apply hp.measurable MeasurableSet.univ, preimage_univ,
    (MeasurableEmbedding.subtype_coe (measurableSet_singleton (0 : constrainedPlane d)).compl).comap_apply,
    image_univ, Subtype.range_coe, measure_compl (measurableSet_singleton _)
      (by rw [hzero]; exact ENNReal.zero_ne_top), hzero, tsub_zero,
    ← univ_prod_univ, Measure.prod_prod] at hh
  exact hh

theorem gaussianMeasure_isFinite {d : ℕ} (hd : 0 < d) :
    IsFiniteMeasure (gaussianMeasure d) := by
  refine ⟨?_⟩
  rw [gaussianMeasure_mass_factorization hd]
  exact ENNReal.mul_lt_top (measure_lt_top _ _) (measure_lt_top _ _)

theorem gaussianMeasure_mass_pos {d : ℕ} (hd : 0 < d) :
    0 < gaussianMeasure d univ := by
  rw [gaussianMeasure_mass_factorization hd]
  exact ENNReal.mul_pos (angularWeighted_mass_pos hd).ne' (radialWeighted_mass_pos d).ne'

def gaussianLaw (d : ℕ) : Measure (constrainedPlane d) :=
  (gaussianMeasure d univ)⁻¹ • gaussianMeasure d

theorem gaussianLaw_isProbability {d : ℕ} (hd : 0 < d) :
    IsProbabilityMeasure (gaussianLaw d) := by
  have := gaussianMeasure_isFinite hd
  refine ⟨?_⟩
  rw [gaussianLaw, Measure.smul_apply, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (gaussianMeasure_mass_pos hd).ne' (measure_ne_top _ _)

end
end IsingBulk.AnisoF002.NegativeHT.Angular


namespace IsingBulk.AnisoF002.NegativeHT.Angular
noncomputable section
open MeasureTheory Polynomial Matrix
open scoped BigOperators

/-- The full ordinary Gaussian squared-Vandermonde integral, with all factorials. -/
theorem ordinary_gaussian_vandermonde_integral (n : ℕ) :
    (∫ x : Fin n → ℝ, Real.exp (-(∑ i, (x i) ^ 2)) *
      RegularTail.vandermondeSquared x) =
        (n.factorial : ℝ) * ∏ i : Fin n, gaussianNorm i.val := by
  exact LinIsing.UISDC.Gaussian.vandermonde_gaussian_original n

end
end IsingBulk.AnisoF002.NegativeHT.Angular


namespace IsingBulk.AnisoF002.NegativeHT.Angular
noncomputable section
open MeasureTheory Set
open scoped BigOperators ENNReal

theorem ordinaryGaussianWeight_center (d : ℕ) (m : ℝ) (q : Fin d → ℝ) :
    ordinaryGaussianWeight (d + 1) (gaussianCenterEquiv d (m, q)) =
      Real.exp (-((d + 1 : ℕ) : ℝ) * m ^ 2) * gaussianWeight (independentChart d q) := by
  rw [ordinaryGaussianWeight, gaussianCenterEquiv_apply, constrained_shift_norm_sq,
    vandermondeSquared_add]
  unfold gaussianWeight planeVandermonde
  rw [neg_add, Real.exp_add]
  ring

def constrainedGaussianIntegral (d : ℕ) : ℝ :=
  ∫ v : constrainedPlane d, gaussianWeight v ∂independentMeasure d

theorem constrainedGaussianIntegral_coordinates (d : ℕ) :
    constrainedGaussianIntegral d =
      ∫ q : Fin d → ℝ, gaussianWeight (independentChart d q) := by
  exact ((independentChart_measurePreserving d).integral_comp
    (independentChart d).toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv.measurableEmbedding
    gaussianWeight).symm

set_option backward.isDefEq.respectTransparency false in
/-- Exact center-coordinate separation, before simplifying the scalar square roots. -/
theorem gaussian_center_integral_factorization (d : ℕ) :
    (∫ x : Fin (d + 1) → ℝ, ordinaryGaussianWeight (d + 1) x) =
      ((d + 1 : ℕ) : ℝ) * Real.sqrt (Real.pi / ((d + 1 : ℕ) : ℝ)) *
        constrainedGaussianIntegral d := by
  have h := (gaussianCenterEquiv_measurePreserving d).integral_comp'
    (ordinaryGaussianWeight (d + 1))
  rw [integral_smul_measure, ENNReal.toReal_ofReal (by positivity)] at h
  have he : (fun z : ℝ × (Fin d → ℝ) =>
      ordinaryGaussianWeight (d + 1) (gaussianCenterEquiv d z)) =
      (fun z => Real.exp (-((d + 1 : ℕ) : ℝ) * z.1 ^ 2) *
        gaussianWeight (independentChart d z.2)) := by
    funext z
    exact ordinaryGaussianWeight_center d z.1 z.2
  rw [he] at h
  rw [Measure.volume_eq_prod ℝ (Fin d → ℝ)] at h
  rw [integral_prod_mul (μ := volume) (ν := volume)
    (fun m : ℝ => Real.exp (-((d + 1 : ℕ) : ℝ) * m ^ 2))
    (fun q : Fin d → ℝ => gaussianWeight (independentChart d q)),
    integral_gaussian, ← constrainedGaussianIntegral_coordinates] at h
  simpa only [smul_eq_mul, mul_assoc] using h.symm

end
end IsingBulk.AnisoF002.NegativeHT.Angular


namespace IsingBulk.AnisoF002.NegativeHT.Angular
noncomputable section
open MeasureTheory Set
open scoped ENNReal

def radialShape (d : ℕ) : ℝ := ((radialPower d : ℝ) + 1) / 2

theorem radialShape_pos (d : ℕ) : 0 < radialShape d := by
  unfold radialShape
  positivity

theorem radialWeighted_mass_gamma (d : ℕ) :
    radialWeighted d univ = ENNReal.ofReal ((1 / 2 : ℝ) * Real.Gamma (radialShape d)) := by
  rw [radialWeighted_eq_Lebesgue_density, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, ← ofReal_integral_eq_lintegral_ofReal
      (radialLebesgueWeight_integrable d)
      (Filter.Eventually.of_forall (fun r => (radialLebesgueWeight_pos d r).le))]
  congr 1
  change (∫ r : Ioi (0 : ℝ),
      (fun x : ℝ => x ^ radialPower d * Real.exp (-x ^ 2)) r.val
        ∂volume.comap (Subtype.val : Ioi (0 : ℝ) → ℝ)) = _
  rw [integral_subtype_comap measurableSet_Ioi
    (fun x : ℝ => x ^ radialPower d * Real.exp (-x ^ 2))]
  simpa only [Real.rpow_natCast, Real.rpow_two, radialShape] using
    (integral_rpow_mul_exp_neg_rpow (p := 2) (q := (radialPower d : ℝ))
      (by norm_num) (by have h := Nat.cast_nonneg (α := ℝ) (radialPower d); linarith))

theorem gaussianLaw_polar_measurePreserving {d : ℕ} (hd : 0 < d) :
    MeasurePreserving (homeomorphUnitSphereProd (constrainedPlane d))
      ((gaussianLaw d).comap
        (Subtype.val : ({0}ᶜ : Set (constrainedPlane d)) → constrainedPlane d))
      ((angularLaw d).prod (radialLaw d)) := by
  have hp := gaussian_polar_measurePreserving d
  refine ⟨hp.measurable, ?_⟩
  rw [gaussianLaw, Measure.comap_smul, Measure.map_smul _ hp.measurable.aemeasurable,
    hp.map_eq, gaussianMeasure_mass_factorization hd, angularLaw, radialLaw,
    Measure.prod_smul_left, Measure.prod_smul_right, smul_smul,
    ENNReal.mul_inv (Or.inl (angularWeighted_mass_pos hd).ne')
      (Or.inr (radialWeighted_mass_pos d).ne')]

end
end IsingBulk.AnisoF002.NegativeHT.Angular


namespace IsingBulk.AnisoF002.NegativeHT.Angular
noncomputable section
open MeasureTheory Set
open scoped BigOperators ENNReal

theorem gaussianLaw_nullSingleton {d : ℕ} (hd : 0 < d) :
    NullSingletonClass (gaussianLaw d) := by
  obtain ⟨v, hv, _⟩ := exists_planeVandermonde_pos hd
  let : Nontrivial (constrainedPlane d) := ⟨⟨v, 0, hv⟩⟩
  refine ⟨fun x => ?_⟩
  rw [gaussianLaw, Measure.smul_apply]
  have hz : gaussianMeasure d {x} = 0 :=
    withDensity_absolutelyContinuous _ _ (measure_singleton x)
  rw [hz, smul_zero]

end
end IsingBulk.AnisoF002.NegativeHT.Angular


namespace IsingBulk.AnisoF002.NegativeHT.Angular
noncomputable section
open MeasureTheory Set
open scoped BigOperators ENNReal

theorem gaussianNorm_pos (n : ℕ) : 0 < gaussianNorm n := by
  unfold gaussianNorm
  exact mul_pos (mul_pos (by positivity) (by exact_mod_cast Nat.factorial_pos n))
    (Real.sqrt_pos.mpr Real.pi_pos)

theorem constrainedGaussianIntegral_full_product (d : ℕ) :
    constrainedGaussianIntegral d =
      ((d + 1).factorial : ℝ) * (∏ i : Fin (d + 1), gaussianNorm i.val) /
        (Real.sqrt Real.pi * Real.sqrt ((d + 1 : ℕ) : ℝ)) := by
  have hi := ordinary_gaussian_vandermonde_integral (d + 1)
  change (∫ x : Fin (d + 1) → ℝ, ordinaryGaussianWeight (d + 1) x) = _ at hi
  rw [gaussian_center_integral_factorization, gaussian_center_scalar] at hi
  apply (eq_div_iff (by positivity)).mpr
  simpa only [mul_comm] using hi

theorem constrainedGaussianIntegral_pos (d : ℕ) : 0 < constrainedGaussianIntegral d := by
  rw [constrainedGaussianIntegral_full_product]
  apply div_pos
  · exact mul_pos (by exact_mod_cast Nat.factorial_pos (d + 1))
      (Finset.prod_pos (fun i _ => gaussianNorm_pos i.val))
  · exact mul_pos (Real.sqrt_pos.mpr Real.pi_pos) (by positivity)

theorem gaussianWeight_integrable (d : ℕ) :
    Integrable (gaussianWeight : constrainedPlane d → ℝ) (independentMeasure d) := by
  exact Integrable.of_integral_ne_zero (constrainedGaussianIntegral_pos d).ne'

theorem gaussianMeasure_mass_exact (d : ℕ) :
    gaussianMeasure d univ = ENNReal.ofReal (constrainedGaussianIntegral d) := by
  rw [gaussianMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (gaussianWeight_integrable d)
      (Filter.Eventually.of_forall gaussianWeight_nonneg)]
  rfl

end
end IsingBulk.AnisoF002.NegativeHT.Angular


namespace IsingBulk.AnisoF002.NegativeHT.Angular
noncomputable section
open MeasureTheory Set
open scoped BigOperators ENNReal

theorem gaussianLaw_integral_weighted_complex (d : ℕ) (f : constrainedPlane d → ℂ) :
    (∫ v, f v ∂gaussianLaw d) =
      (constrainedGaussianIntegral d)⁻¹ •
        ∫ v, gaussianWeight v • f v ∂independentMeasure d := by
  rw [gaussianLaw, integral_smul_measure, gaussianMeasure_mass_exact, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (constrainedGaussianIntegral_pos d).le,
    gaussianMeasure, integral_withDensity_eq_integral_toReal_smul
      (continuous_gaussianWeight d).measurable.ennreal_ofReal
      (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  simp only [ENNReal.toReal_ofReal (gaussianWeight_nonneg _)]

theorem gaussianWeight_cancel_exp {d : ℕ} (v : constrainedPlane d) :
    gaussianWeight v * Real.exp (‖v‖ ^ 2) = planeVandermonde v := by
  unfold gaussianWeight
  calc
    _ = planeVandermonde v * (Real.exp (-‖v‖ ^ 2) * Real.exp (‖v‖ ^ 2)) := by ring
    _ = _ := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]

theorem radialLebesgueWeight_cancel_exp (d : ℕ) (r : Ioi (0 : ℝ)) :
    radialLebesgueWeight d r * Real.exp (r.val ^ 2) = r.val ^ radialPower d := by
  unfold radialLebesgueWeight
  rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]

end
end IsingBulk.AnisoF002.NegativeHT.Angular


namespace IsingBulk.AnisoF002.NegativeHT

open MeasureTheory Set Filter
open scoped Topology

noncomputable section

theorem radial_denominator_re_pos {τ : ℝ} {h : ℂ}
    (hτ : 0 < τ) (hh : 0 < h.re) {x : ℝ} (hx : 0 ≤ x) :
    0 < ((τ : ℂ) + h * x).re := by
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re,
    Complex.ofReal_im, mul_zero, sub_zero]
  exact add_pos_of_pos_of_nonneg hτ (mul_nonneg hh.le hx)

end

end IsingBulk.AnisoF002.NegativeHT


namespace IsingBulk.AnisoF002.NegativeHT

open Filter
open scoped Topology BigOperators

noncomputable section

def angleSum (n : ℕ) : (Fin n → ℂ) →L[ℂ] ℂ :=
  ∑ i : Fin n, ContinuousLinearMap.proj i

theorem angleSum_apply (n : ℕ) (v : Fin n → ℂ) : angleSum n v=∑ i, v i := by
  simp [angleSum]

end

end IsingBulk.AnisoF002.NegativeHT


namespace IsingBulk.AnisoF002.NegativeHT
noncomputable section
open Set Filter
open scoped Topology BigOperators

def zeroSumDisplacements (n : ℕ) : Submodule ℂ (Fin n → ℂ) := (angleSum n).ker

end
end IsingBulk.AnisoF002.NegativeHT


namespace IsingBulk.AnisoF002.NegativeHT.Angular
noncomputable section
open MeasureTheory Set
open scoped BigOperators ENNReal

def complexPlaneEmbedding {d : ℕ} (v : constrainedPlane d) : zeroSumDisplacements (d + 1) :=
  ⟨fun i => ((v : Ambient d) i : ℂ), by
    change angleSum (d + 1) (fun i => ((v : Ambient d) i : ℂ)) = 0
    rw [angleSum_apply, ← Complex.ofReal_sum, constrained_sum, Complex.ofReal_zero]⟩

theorem continuous_complexPlaneEmbedding (d : ℕ) :
    Continuous (complexPlaneEmbedding (d := d)) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  exact Complex.continuous_ofReal.comp
    ((PiLp.continuous_apply 2 (fun _ : Fin (d + 1) => ℝ) i).comp continuous_subtype_val)

theorem gaussianLaw_integral_polar_complex {d : ℕ} (hd : 0 < d)
    (f : constrainedPlane d → ℂ) :
    (∫ v : constrainedPlane d, f v ∂gaussianLaw d) =
      ∫ z : AngularSphere d × Ioi (0 : ℝ), f (z.2.val • z.1.val)
        ∂(angularLaw d).prod (radialLaw d) := by
  have := gaussianLaw_nullSingleton hd
  let e := homeomorphUnitSphereProd (constrainedPlane d)
  let F : AngularSphere d × Ioi (0 : ℝ) → ℂ := fun z => f (z.2.val • z.1.val)
  calc
    _ = ∫ v : ({0}ᶜ : Set (constrainedPlane d)), f v.val
        ∂(gaussianLaw d).comap Subtype.val := by
      rw [integral_subtype_comap (measurableSet_singleton _).compl f, restrict_compl_singleton]
    _ = ∫ v : ({0}ᶜ : Set (constrainedPlane d)), F (e v)
        ∂(gaussianLaw d).comap Subtype.val := by
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro v
      have he := congrArg Subtype.val (e.symm_apply_apply v)
      exact (congrArg f he).symm
    _ = _ := (gaussianLaw_polar_measurePreserving hd).integral_comp e.measurableEmbedding F

theorem radialLaw_integral_cancel_gaussian_any (d : ℕ) (f : ℝ → ℂ) :
    (∫ r : Ioi (0 : ℝ), Real.exp (r.val ^ 2) • f r.val ∂radialLaw d) =
      ((1 / 2 : ℝ) * Real.Gamma (radialShape d))⁻¹ •
        ∫ r in Ioi (0 : ℝ), r ^ radialPower d • f r := by
  rw [radialLaw, integral_smul_measure, ENNReal.toReal_inv, radialWeighted_mass_gamma,
    ENNReal.toReal_ofReal (mul_nonneg (by norm_num)
      (Real.Gamma_pos_of_pos (radialShape_pos d)).le),
    radialWeighted_eq_Lebesgue_density,
    integral_withDensity_eq_integral_toReal_smul
      (continuous_radialLebesgueWeight d).measurable.ennreal_ofReal
      (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  simp_rw [ENNReal.toReal_ofReal (radialLebesgueWeight_pos d _).le, smul_smul,
    radialLebesgueWeight_cancel_exp]
  rw [show (∫ r : Ioi (0 : ℝ), r.val ^ radialPower d • f r.val ∂positiveLebesgue) =
      ∫ r in Ioi (0 : ℝ), r ^ radialPower d • f r from
    integral_subtype_comap measurableSet_Ioi (fun r : ℝ => r ^ radialPower d • f r)]

theorem vandermonde_full_polar_integral {d : ℕ} (hd : 0 < d)
    (f : constrainedPlane d → ℂ)
    (hi : Integrable (fun z : AngularSphere d × Ioi (0 : ℝ) =>
      Real.exp (z.2.val ^ 2) • f (z.2.val • z.1.val))
        ((angularLaw d).prod (radialLaw d))) :
    (∫ v : constrainedPlane d, planeVandermonde v • f v ∂independentMeasure d) =
      (2 * constrainedGaussianIntegral d / Real.Gamma (radialShape d)) •
        ∫ r in Ioi (0 : ℝ), r ^ radialPower d •
          (∫ θ : AngularSphere d, f (r • θ.val) ∂angularLaw d) := by
  have := angularLaw_isProbability hd
  have hG : constrainedGaussianIntegral d ≠ 0 := (constrainedGaussianIntegral_pos d).ne'
  have hΓ : Real.Gamma (radialShape d) ≠ 0 := (Real.Gamma_pos_of_pos (radialShape_pos d)).ne'
  have hnorm (θ : AngularSphere d) (r : Ioi (0 : ℝ)) : ‖r.val • θ.val‖ = r.val := by
    have hθ : ‖θ.val‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using θ.property
    rw [norm_smul, Real.norm_of_nonneg r.property.le, hθ, mul_one]
  calc
    _ = constrainedGaussianIntegral d •
        (∫ v : constrainedPlane d, Real.exp (‖v‖ ^ 2) • f v ∂gaussianLaw d) := by
      rw [gaussianLaw_integral_weighted_complex]
      simp_rw [smul_smul, gaussianWeight_cancel_exp]
      rw [mul_inv_cancel₀ hG, one_smul]
    _ = constrainedGaussianIntegral d •
        (∫ z : AngularSphere d × Ioi (0 : ℝ),
          Real.exp (z.2.val ^ 2) • f (z.2.val • z.1.val)
            ∂(angularLaw d).prod (radialLaw d)) := by
      rw [gaussianLaw_integral_polar_complex hd]
      simp_rw [hnorm]
    _ = constrainedGaussianIntegral d •
        (∫ r : Ioi (0 : ℝ), Real.exp (r.val ^ 2) •
          (∫ θ : AngularSphere d, f (r.val • θ.val) ∂angularLaw d) ∂radialLaw d) := by
      rw [integral_prod_symm _ hi]
      simp_rw [integral_smul]
    _ = _ := by
      rw [radialLaw_integral_cancel_gaussian_any d
        (fun r : ℝ => ∫ θ : AngularSphere d, f (r • θ.val) ∂angularLaw d), smul_smul]
      congr 1
      field_simp

end
end IsingBulk.AnisoF002.NegativeHT.Angular


namespace BoundaryJets.Appendix
noncomputable section
open MeasureTheory Set Metric
open IsingBulk.AnisoF002.NegativeHT.Angular
open scoped Topology BigOperators ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

theorem compact_gaussian_polar_integrable {d : ℕ} (hd : 0<d)
    (f : constrainedPlane d → ℂ) (hi : Integrable f (gaussianLaw d)) :
    Integrable (fun z : AngularSphere d × Ioi (0 : ℝ) => f (z.2.val • z.1.val))
      ((angularLaw d).prod (radialLaw d)) := by
  let e := homeomorphUnitSphereProd (constrainedPlane d)
  have hi' : Integrable (fun v : ({0}ᶜ : Set (constrainedPlane d)) => f v.val)
      ((gaussianLaw d).comap Subtype.val) :=
    (integrableOn_iff_comap_subtypeVal (measurableSet_singleton _).compl).mp hi.integrableOn
  apply ((gaussianLaw_polar_measurePreserving hd).integrable_comp_emb e.measurableEmbedding).mp
  apply hi'.congr
  exact Filter.Eventually.of_forall fun v =>
    (congrArg f (congrArg Subtype.val (e.symm_apply_apply v))).symm

theorem small_ball_polar_lift_integrable {d : ℕ} (hd : 0<d) (R : ℝ)
    (f : constrainedPlane d → ℂ) (hf : ContinuousOn f (closedBall 0 R)) :
    Integrable (fun z : AngularSphere d × Ioi (0 : ℝ) =>
      Real.exp (z.2.val^2) • (closedBall (0 : constrainedPlane d) R).indicator f
        (z.2.val • z.1.val)) ((angularLaw d).prod (radialLaw d)) := by
  have := gaussianLaw_isProbability hd
  have hc : ContinuousOn (fun v : constrainedPlane d => Real.exp (‖v‖^2) • f v)
      (closedBall 0 R) :=
    (Real.continuous_exp.comp (continuous_norm.pow 2)).continuousOn.smul hf
  have hi := (hc.integrableOn_compact (isCompact_closedBall (0 : constrainedPlane d) R)
    (μ := gaussianLaw d)).integrable_indicator measurableSet_closedBall
  have he : (closedBall (0 : constrainedPlane d) R).indicator
      (fun v => Real.exp (‖v‖^2) • f v)=
      (fun v => Real.exp (‖v‖^2) • (closedBall (0 : constrainedPlane d) R).indicator f v) := by
    funext v
    by_cases hv : v∈closedBall (0 : constrainedPlane d) R <;> simp [hv]
  rw [he] at hi
  have hp := compact_gaussian_polar_integrable hd _ hi
  convert hp using 1
  funext z
  have htheta : ‖z.1.val‖=1 := by simpa only [mem_sphere,dist_zero_right] using z.1.property
  rw [norm_smul,Real.norm_of_nonneg z.2.property.le,htheta,mul_one]

theorem small_ball_vandermonde_integrable {d : ℕ} (a : ℝ)
    {f : constrainedPlane d → ℂ} (hf : ContinuousOn f (closedBall 0 a)) :
    Integrable (fun v => planeVandermonde v •
      (closedBall (0 : constrainedPlane d) a).indicator f v) (independentMeasure d) := by
  have hc : ContinuousOn (fun v : constrainedPlane d => planeVandermonde v • f v)
      (closedBall 0 a) := (continuous_planeVandermonde d).continuousOn.smul hf
  have hi := (hc.integrableOn_compact (isCompact_closedBall (0 : constrainedPlane d) a)
    (μ := independentMeasure d)).integrable_indicator measurableSet_closedBall
  apply hi.congr
  exact Filter.Eventually.of_forall fun v => by
    by_cases hv : v∈closedBall (0 : constrainedPlane d) a <;> simp [hv]

theorem small_ball_vandermonde_polar {d : ℕ} (hd : 0<d) {a : ℝ} (ha : 0≤a)
    {f : constrainedPlane d → ℂ} (hf : ContinuousOn f (closedBall 0 a)) :
    (∫ v : constrainedPlane d,planeVandermonde v •
      (closedBall (0 : constrainedPlane d) a).indicator f v ∂independentMeasure d)=
      (2*constrainedGaussianIntegral d/Real.Gamma (radialShape d)) •
        ∫ r : ℝ in 0..a,r^radialPower d •
          (∫ theta : AngularSphere d,f (r • theta.val) ∂angularLaw d) := by
  rw [vandermonde_full_polar_integral hd _ (small_ball_polar_lift_integrable hd a f hf)]
  congr 1
  let F : ℝ → ℂ := fun r => r^radialPower d •
    (∫ theta : AngularSphere d,f (r • theta.val) ∂angularLaw d)
  calc
    _ = ∫ r in Ioi (0 : ℝ),(Iic a).indicator F r := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro r hr
      have hnorm (theta : AngularSphere d) : ‖r • theta.val‖=r := by
        have hn : ‖theta.val‖=1 := by simpa only [mem_sphere,dist_zero_right] using theta.property
        rw [norm_smul,Real.norm_of_nonneg hr.le,hn,mul_one]
      by_cases hra : r≤a
      · rw [Set.indicator_of_mem (show r∈Iic a from hra)]
        change r^radialPower d • (∫ theta : AngularSphere d,
          (closedBall (0 : constrainedPlane d) a).indicator f (r • theta.val) ∂angularLaw d)=F r
        dsimp only [F]
        congr 1
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun theta => by
          change (closedBall (0 : constrainedPlane d) a).indicator f (r • theta.val)=f (r • theta.val)
          rw [Set.indicator_of_mem (show r • theta.val∈closedBall (0 : constrainedPlane d) a by
            simpa only [mem_closedBall,dist_zero_right,hnorm] using hra)]
      · rw [Set.indicator_of_notMem (show r∉Iic a from hra)]
        change r^radialPower d • (∫ theta : AngularSphere d,
          (closedBall (0 : constrainedPlane d) a).indicator f (r • theta.val) ∂angularLaw d)=0
        have he : (fun theta : AngularSphere d =>
            (closedBall (0 : constrainedPlane d) a).indicator f (r • theta.val))=fun _ => 0 := by
          funext theta
          exact Set.indicator_of_notMem (by simpa only [mem_closedBall,dist_zero_right,hnorm] using hra) f
        rw [he,integral_zero,smul_zero]
    _ = ∫ r in Ioc (0 : ℝ) a,F r := by
      rw [integral_indicator measurableSet_Iic,Measure.restrict_restrict measurableSet_Iic]
      rw [show Iic a ∩ Ioi (0 : ℝ)=Ioc 0 a by ext r;exact and_comm]
    _ = ∫ r : ℝ in 0..a,F r := (intervalIntegral.integral_of_le ha).symm

end
end BoundaryJets.Appendix

