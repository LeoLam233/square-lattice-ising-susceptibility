import IsingCommon.UISDCLocalGaussianIBP
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Gamma

/-! Selected source declarations for the fixed-momentum Gaussian and beta periods.
The checked dependencies, original byte hashes and source ranges are recorded
in the derivation inventory shipped with this project. -/

namespace BoundaryJets.Appendix
noncomputable section
open MeasureTheory Set
open IsingBulk.AnisoF002.NegativeHT.Angular
open IsingBulk.AnisoF002.RegularTail
open scoped BigOperators ENNReal

def partialMehtaProduct (l : ℕ) : ℝ :=
  ∏ i : Fin l, (i.val.factorial : ℝ) / (2 : ℝ) ^ i.val

def retainedVandermonde (N l : ℕ) (hl : l ≤ N) (x : Fin N → ℝ) : ℝ :=
  vandermondeSquared (fun i : Fin l => x (Fin.castLE hl i))

def ordinaryPartialGaussian (N l : ℕ) (hl : l ≤ N) (x : Fin N → ℝ) : ℝ :=
  Real.exp (-(∑ i, x i ^ 2)) * retainedVandermonde N l hl x

def partialPlaneVandermonde (d l : ℕ) (hl : l ≤ d + 1) (v : constrainedPlane d) : ℝ :=
  retainedVandermonde (d + 1) l hl (fun i => (v : Ambient d) i)

def partialGaussianWeight (d l : ℕ) (hl : l ≤ d + 1) (v : constrainedPlane d) : ℝ :=
  Real.exp (-‖v‖ ^ 2) * partialPlaneVandermonde d l hl v

def partialGaussianConstant (d l : ℕ) : ℝ :=
  (l.factorial : ℝ) * (Real.sqrt Real.pi) ^ d * partialMehtaProduct l /
    Real.sqrt ((d + 1 : ℕ) : ℝ)

private def partialAppendEquiv (l k : ℕ) :
    ((Fin l → ℝ) × (Fin k → ℝ)) ≃ᵐ (Fin (l + k) → ℝ) :=
  (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin l ⊕ Fin k => ℝ)).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ : Fin (l + k) => ℝ) finSumFinEquiv)

private theorem partialAppendEquiv_apply (l k : ℕ) (p : (Fin l → ℝ) × (Fin k → ℝ)) :
    partialAppendEquiv l k p = Fin.append p.1 p.2 := by
  ext i
  induction i using Fin.addCases with
  | left i =>
    simp [partialAppendEquiv, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
    rfl
  | right i =>
    simp [partialAppendEquiv, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
    rfl

private theorem partialAppendEquiv_volume (l k : ℕ) :
    MeasurePreserving (partialAppendEquiv l k) volume volume :=
  (volume_measurePreserving_piCongrLeft (fun _ : Fin (l + k) => ℝ) finSumFinEquiv).comp
    (volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin l ⊕ Fin k => ℝ))

theorem gaussianNorm_product_all (l : ℕ) :
    (∏ i : Fin l, gaussianNorm i.val) =
      (Real.sqrt Real.pi) ^ l * partialMehtaProduct l := by
  unfold gaussianNorm partialMehtaProduct
  simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, Finset.prod_div_distrib, one_div_pow, div_mul_eq_mul_div]
  ring

theorem gaussian_integral_plain (k : ℕ) :
    (∫ x : Fin k → ℝ, Real.exp (-(∑ i, x i ^ 2))) = (Real.sqrt Real.pi) ^ k := by
  have he (x : Fin k → ℝ) : Real.exp (-(∑ i, x i ^ 2)) = ∏ i, Real.exp (-(x i) ^ 2) := by
    rw [← Real.exp_sum, Finset.sum_neg_distrib]
  simp_rw [he]
  rw [integral_fintype_prod_volume_eq_prod (fun (_i : Fin k) (t : ℝ) => Real.exp (-t ^ 2))]
  simp only [show (∫ t : ℝ, Real.exp (-t ^ 2)) = Real.sqrt Real.pi by
    simpa using integral_gaussian (1 : ℝ), Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]

theorem ordinary_partial_gaussian_integral (N l : ℕ) (hl : l ≤ N) :
    (∫ x : Fin N → ℝ, ordinaryPartialGaussian N l hl x) =
      (l.factorial : ℝ) * (Real.sqrt Real.pi) ^ N * partialMehtaProduct l := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hl
  have he (p : (Fin l → ℝ) × (Fin k → ℝ)) :
      ordinaryPartialGaussian (l + k) l hl (partialAppendEquiv l k p) =
        ordinaryGaussianWeight l p.1 * Real.exp (-(∑ i, p.2 i ^ 2)) := by
    rw [partialAppendEquiv_apply]
    unfold ordinaryPartialGaussian retainedVandermonde ordinaryGaussianWeight
    have hv : (fun i : Fin l => Fin.append p.1 p.2 (Fin.castLE hl i)) = p.1 := by
      funext i
      change Fin.append p.1 p.2 (Fin.castAdd k i) = p.1 i
      simp
    rw [hv, Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right, neg_add, Real.exp_add]
    ring
  have h := (partialAppendEquiv_volume l k).integral_comp' (ordinaryPartialGaussian (l + k) l hl)
  simp_rw [he] at h
  rw [Measure.volume_eq_prod (Fin l → ℝ) (Fin k → ℝ),
    integral_prod_mul (μ := volume) (ν := volume)
      (ordinaryGaussianWeight l)
      (fun x : Fin k → ℝ => Real.exp (-(∑ i, x i ^ 2))),
    gaussian_integral_plain] at h
  have ho := LinIsing.UISDC.Gaussian.vandermonde_gaussian_original l
  change (∫ x, ordinaryGaussianWeight l x) = _ at ho
  rw [ho, gaussianNorm_product_all] at h
  rw [← h, pow_add]
  ring

theorem partial_gaussian_center (d l : ℕ) (hl : l ≤ d + 1)
    (m : ℝ) (q : Fin d → ℝ) :
    ordinaryPartialGaussian (d + 1) l hl (gaussianCenterEquiv d (m, q)) =
      Real.exp (-((d + 1 : ℕ) : ℝ) * m ^ 2) *
        partialGaussianWeight d l hl (independentChart d q) := by
  rw [ordinaryPartialGaussian, gaussianCenterEquiv_apply, constrained_shift_norm_sq]
  unfold partialGaussianWeight partialPlaneVandermonde retainedVandermonde
  rw [vandermondeSquared_add, neg_add, Real.exp_add]
  ring

theorem partial_gaussian_coordinates (d l : ℕ) (hl : l ≤ d + 1) :
    (∫ v, partialGaussianWeight d l hl v ∂independentMeasure d) =
      ∫ q : Fin d → ℝ, partialGaussianWeight d l hl (independentChart d q) := by
  exact ((independentChart_measurePreserving d).integral_comp
    (independentChart d).toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv.measurableEmbedding
    (partialGaussianWeight d l hl)).symm

set_option backward.isDefEq.respectTransparency false in
theorem partial_gaussian_center_factorization (d l : ℕ) (hl : l ≤ d + 1) :
    (∫ x : Fin (d + 1) → ℝ, ordinaryPartialGaussian (d + 1) l hl x) =
      Real.sqrt Real.pi * Real.sqrt ((d + 1 : ℕ) : ℝ) *
        ∫ v, partialGaussianWeight d l hl v ∂independentMeasure d := by
  have h := (gaussianCenterEquiv_measurePreserving d).integral_comp'
    (ordinaryPartialGaussian (d + 1) l hl)
  rw [integral_smul_measure, ENNReal.toReal_ofReal (by positivity)] at h
  have he : (fun z : ℝ × (Fin d → ℝ) =>
      ordinaryPartialGaussian (d + 1) l hl (gaussianCenterEquiv d z)) =
      (fun z => Real.exp (-((d + 1 : ℕ) : ℝ) * z.1 ^ 2) *
        partialGaussianWeight d l hl (independentChart d z.2)) := by
    funext z
    exact partial_gaussian_center d l hl z.1 z.2
  rw [he, Measure.volume_eq_prod ℝ (Fin d → ℝ),
    integral_prod_mul (μ := volume) (ν := volume)
      (fun m : ℝ => Real.exp (-((d + 1 : ℕ) : ℝ) * m ^ 2))
      (fun q : Fin d → ℝ => partialGaussianWeight d l hl (independentChart d q)),
    integral_gaussian, ← partial_gaussian_coordinates] at h
  simpa only [smul_eq_mul, ← mul_assoc, gaussian_center_scalar] using h.symm

theorem partial_gaussian_period (d l : ℕ) (hl : l ≤ d + 1) :
    (∫ v, partialGaussianWeight d l hl v ∂independentMeasure d) =
      partialGaussianConstant d l := by
  have h := ordinary_partial_gaussian_integral (d + 1) l hl
  rw [partial_gaussian_center_factorization] at h
  unfold partialGaussianConstant
  rw [pow_succ] at h
  apply (mul_left_cancel₀ (show Real.sqrt Real.pi * Real.sqrt ((d + 1 : ℕ) : ℝ) ≠ 0 by positivity))
  rw [h]
  field_simp

theorem partialPlaneVandermonde_scaling (d l : ℕ) (hl : l ≤ d + 1)
    (v : constrainedPlane d) (r : ℝ) :
    partialPlaneVandermonde d l hl (r • v) =
      r ^ (2 * l.choose 2) * partialPlaneVandermonde d l hl v := by
  exact vandermonde_scaling (fun i : Fin l => (v : Ambient d) (Fin.castLE hl i)) r

theorem partial_gaussian_period_sqrt_scale (d l : ℕ) (hl : l ≤ d + 1)
    {t : ℝ} (ht : 0 < t) :
    (∫ v : constrainedPlane d,
      Real.exp (-t * ‖v‖ ^ 2) * partialPlaneVandermonde d l hl v ∂independentMeasure d) =
      (Real.sqrt t)⁻¹ ^ (d + 2 * l.choose 2) * partialGaussianConstant d l := by
  let r := Real.sqrt t
  have hr : 0 < r := Real.sqrt_pos.mpr ht
  have hr2 : r ^ 2 = t := Real.sq_sqrt ht.le
  have he (v : constrainedPlane d) :
      Real.exp (-t * ‖v‖ ^ 2) * partialPlaneVandermonde d l hl v =
        r⁻¹ ^ (2 * l.choose 2) * partialGaussianWeight d l hl (r • v) := by
    rw [partialGaussianWeight, partialPlaneVandermonde_scaling, norm_smul,
      Real.norm_of_nonneg hr.le, mul_pow, hr2]
    have hc : r⁻¹ ^ (2 * l.choose 2) * r ^ (2 * l.choose 2) = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ hr.ne', one_pow]
    simp only [← neg_mul]
    calc
      _ = (r⁻¹ ^ (2 * l.choose 2) * r ^ (2 * l.choose 2)) *
          (Real.exp (-t * ‖v‖ ^ 2) * partialPlaneVandermonde d l hl v) := by rw [hc, one_mul]
      _ = _ := by ring
  simp_rw [he]
  rw [integral_const_mul, Measure.integral_comp_smul_of_nonneg
    (independentMeasure d) (partialGaussianWeight d l hl) r (hR := hr.le),
    constrained_finrank, smul_eq_mul, partial_gaussian_period]
  simp only [r, inv_pow, pow_add, mul_assoc]
  ring

theorem partial_gaussian_period_affine (d l : ℕ) (hl : l ≤ d + 1)
    {t : ℝ} (ht : 0 < t) (s : ℝ) :
    (∫ v : constrainedPlane d,
      Real.exp (-t * (∑ i, ((v : Ambient d) i + s / (d + 1 : ℕ)) ^ 2)) *
        retainedVandermonde (d + 1) l hl
          (fun i => (v : Ambient d) i + s / (d + 1 : ℕ)) ∂independentMeasure d) =
      Real.exp (-t * s ^ 2 / (d + 1 : ℕ)) *
        ((Real.sqrt t)⁻¹ ^ (d + 2 * l.choose 2) * partialGaussianConstant d l) := by
  have hn : ((d + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have he (v : constrainedPlane d) :
      Real.exp (-t * (∑ i, ((v : Ambient d) i + s / (d + 1 : ℕ)) ^ 2)) *
        retainedVandermonde (d + 1) l hl
          (fun i => (v : Ambient d) i + s / (d + 1 : ℕ)) =
      Real.exp (-t * s ^ 2 / (d + 1 : ℕ)) *
        (Real.exp (-t * ‖v‖ ^ 2) * partialPlaneVandermonde d l hl v) := by
    rw [constrained_shift_norm_sq]
    unfold retainedVandermonde partialPlaneVandermonde
    rw [vandermondeSquared_add]
    have hp : -t * (‖v‖ ^ 2 + ((d + 1 : ℕ) : ℝ) *
        (s / ((d + 1 : ℕ) : ℝ)) ^ 2) =
        -t * s ^ 2 / ((d + 1 : ℕ) : ℝ) + -t * ‖v‖ ^ 2 := by
      field_simp
      ring
    rw [hp, Real.exp_add]
    exact mul_assoc _ _ _
  simp_rw [he]
  rw [integral_const_mul, partial_gaussian_period_sqrt_scale d l hl ht]

theorem sqrt_power_as_rpow {t : ℝ} (ht : 0 ≤ t) (m : ℕ) :
    Real.sqrt t ^ m = t ^ ((m : ℝ) / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ht]
  congr 1
  ring

theorem partial_gaussian_exponent (d l : ℕ) {t : ℝ} (ht : 0 < t) :
    (Real.sqrt t)⁻¹ ^ (d + 2 * l.choose 2) =
      t ^ (-((d : ℝ) + (l : ℝ) * ((l : ℝ) - 1)) / 2) := by
  rw [inv_pow, sqrt_power_as_rpow ht.le, ← Real.rpow_neg ht.le]
  congr 1
  have h := vandermonde_degree l
  push_cast
  nlinarith

theorem gaussian_period_arbitrary_retention (d l : ℕ) (hl : l ≤ d + 1)
    {t : ℝ} (ht : 0 < t) (s : ℝ) :
    (∫ v : constrainedPlane d,
      Real.exp (-t * (∑ i, ((v : Ambient d) i + s / (d + 1 : ℕ)) ^ 2)) *
        retainedVandermonde (d + 1) l hl
          (fun i => (v : Ambient d) i + s / (d + 1 : ℕ)) ∂independentMeasure d) =
      (Real.pi ^ ((d : ℝ) / 2) * (l.factorial : ℝ) * partialMehtaProduct l /
        Real.sqrt ((d + 1 : ℕ) : ℝ)) *
      t ^ (-((d : ℝ) + (l : ℝ) * ((l : ℝ) - 1)) / 2) *
      Real.exp (-t * s ^ 2 / (d + 1 : ℕ)) := by
  rw [partial_gaussian_period_affine d l hl ht s, partial_gaussian_exponent d l ht]
  unfold partialGaussianConstant
  rw [sqrt_power_as_rpow Real.pi_pos.le d]
  ring

end
end BoundaryJets.Appendix

namespace BoundaryJets.Appendix
noncomputable section
open MeasureTheory Set Filter
open IsingBulk.AnisoF002.NegativeHT.Angular
open scoped ENNReal

def partialRadialPower (d l : ℕ) : ℕ := d - 1 + 2 * l.choose 2

def partialRadialShape (d l : ℕ) : ℝ := ((partialRadialPower d l : ℝ) + 1) / 2

theorem partialRadialShape_pos (d l : ℕ) : 0 < partialRadialShape d l := by
  unfold partialRadialShape
  positivity

theorem partialRadialShape_eq {d : ℕ} (hd : 0 < d) (l : ℕ) :
    partialRadialShape d l = ((d : ℝ) + (l : ℝ) * ((l : ℝ) - 1)) / 2 := by
  have hdeg := IsingBulk.AnisoF002.RegularTail.vandermonde_degree l
  unfold partialRadialShape partialRadialPower
  rw [Nat.cast_add, Nat.cast_sub (show 1 ≤ d by omega), Nat.cast_one]
  push_cast
  nlinarith

def partialAngularIntegral (d l : ℕ) (hl : l ≤ d + 1) : ℂ :=
  ∫ θ : AngularSphere d, (partialPlaneVandermonde d l hl θ.val : ℂ) ∂angularSurface d

theorem radial_power_integral (d e : ℕ) (f : ℝ → ℂ) :
    (∫ r : Ioi (0 : ℝ), (r.val : ℂ) ^ e * f (r.val ^ 2)
      ∂Measure.volumeIoiPow (d - 1)) =
      ∫ r in Ioi (0 : ℝ), (r : ℂ) ^ (d - 1 + e) * f (r ^ 2) := by
  rw [Measure.volumeIoiPow, integral_withDensity_eq_integral_toReal_smul
    (measurable_subtype_coe.pow_const _).ennreal_ofReal
    (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  have he : (fun r : Ioi (0 : ℝ) =>
      (ENNReal.ofReal (r.val ^ (d - 1))).toReal •
        ((r.val : ℂ) ^ e * f (r.val ^ 2))) =
      (fun r : Ioi (0 : ℝ) => (r.val : ℂ) ^ (d - 1 + e) * f (r.val ^ 2)) := by
    funext r
    rw [ENNReal.toReal_ofReal (pow_nonneg r.property.le _), Complex.real_smul,
      Complex.ofReal_pow, pow_add]
    ring
  rw [he]
  exact integral_subtype_comap measurableSet_Ioi
    (fun r : ℝ => (r : ℂ) ^ (d - 1 + e) * f (r ^ 2))

theorem partial_radial_angular_factor {d : ℕ} (hd : 0 < d)
    (l : ℕ) (hl : l ≤ d + 1) (f : ℝ → ℂ) :
    (∫ v : constrainedPlane d, (partialPlaneVandermonde d l hl v : ℂ) * f (‖v‖ ^ 2)
      ∂independentMeasure d) =
      partialAngularIntegral d l hl *
        ∫ r in Ioi (0 : ℝ), (r : ℂ) ^ partialRadialPower d l * f (r ^ 2) := by
  obtain ⟨v, hv, _⟩ := exists_planeVandermonde_pos hd
  let : Nontrivial (constrainedPlane d) := ⟨⟨v, 0, hv⟩⟩
  let g : AngularSphere d × Ioi (0 : ℝ) → ℂ := fun a =>
    (partialPlaneVandermonde d l hl a.1.val : ℂ) *
      ((a.2.val : ℂ) ^ (2 * l.choose 2) * f (a.2.val ^ 2))
  have he (v : ({0}ᶜ : Set (constrainedPlane d))) :
      g (homeomorphUnitSphereProd (constrainedPlane d) v) =
      (partialPlaneVandermonde d l hl v.val : ℂ) * f (‖v.val‖ ^ 2) := by
    let a := homeomorphUnitSphereProd (constrainedPlane d) v
    have hrec : a.2.val • a.1.val = v.val :=
      congrArg Subtype.val ((homeomorphUnitSphereProd (constrainedPlane d)).symm_apply_apply v)
    have hnorm : ‖v.val‖ = a.2.val := by
      exact (homeomorphUnitSphereProd_apply_snd_coe (constrainedPlane d) v).symm
    rw [← hrec, partialPlaneVandermonde_scaling]
    rw [hrec, hnorm]
    dsimp [g]
    push_cast
    ring
  calc
    _ = ∫ v : ({0}ᶜ : Set (constrainedPlane d)),
        (partialPlaneVandermonde d l hl v.val : ℂ) * f (‖v.val‖ ^ 2)
        ∂(independentMeasure d).comap Subtype.val := by
      rw [integral_subtype_comap (measurableSet_singleton _).compl
        (fun v => (partialPlaneVandermonde d l hl v : ℂ) * f (‖v‖ ^ 2)),
        restrict_compl_singleton]
    _ = ∫ a, g a ∂(angularSurface d).prod (Measure.volumeIoiPow (d - 1)) := by
      have h := (independentMeasure d).measurePreserving_homeomorphUnitSphereProd.integral_comp
        (homeomorphUnitSphereProd (constrainedPlane d)).measurableEmbedding g
      simpa only [Function.comp_def, he, constrained_finrank, angularSurface] using h
    _ = _ := by
      change (∫ a : AngularSphere d × Ioi (0 : ℝ),
        (partialPlaneVandermonde d l hl a.1.val : ℂ) *
          ((a.2.val : ℂ) ^ (2 * l.choose 2) * f (a.2.val ^ 2))
        ∂(angularSurface d).prod (Measure.volumeIoiPow (d - 1))) = _
      rw [integral_prod_mul
        (fun θ : AngularSphere d => (partialPlaneVandermonde d l hl θ.val : ℂ))
        (fun r : Ioi (0 : ℝ) => (r.val : ℂ) ^ (2 * l.choose 2) * f (r.val ^ 2)),
        radial_power_integral]
      rfl

theorem partial_radial_gaussian_integral (d l : ℕ) :
    (∫ r in Ioi (0 : ℝ), (r : ℂ) ^ partialRadialPower d l *
      (Real.exp (-r ^ 2) : ℂ)) = (Real.Gamma (partialRadialShape d l) : ℂ) / 2 := by
  have h := integral_rpow_mul_exp_neg_rpow (p := 2) (q := (partialRadialPower d l : ℝ))
    (by norm_num) (by have := Nat.cast_nonneg (α := ℝ) (partialRadialPower d l); linarith)
  have hr : (∫ r in Ioi (0 : ℝ), r ^ partialRadialPower d l * Real.exp (-r ^ 2)) =
      (1 / 2 : ℝ) * Real.Gamma (partialRadialShape d l) := by
    simpa only [Real.rpow_natCast, Real.rpow_two, partialRadialShape] using h
  rw [show (fun r : ℝ => (r : ℂ) ^ partialRadialPower d l * (Real.exp (-r ^ 2) : ℂ)) =
      (fun r : ℝ => ((r ^ partialRadialPower d l * Real.exp (-r ^ 2) : ℝ) : ℂ)) by
        funext r; push_cast; rfl]
  have hi : (∫ r in Ioi (0 : ℝ), ((r ^ partialRadialPower d l * Real.exp (-r ^ 2) : ℝ) : ℂ)) =
      ((∫ r in Ioi (0 : ℝ), r ^ partialRadialPower d l * Real.exp (-r ^ 2) : ℝ) : ℂ) := integral_ofReal
  rw [hi, hr]
  push_cast
  ring

theorem partialAngularIntegral_eq {d : ℕ} (hd : 0 < d) (l : ℕ) (hl : l ≤ d + 1) :
    partialAngularIntegral d l hl =
      2 * (partialGaussianConstant d l : ℂ) / (Real.Gamma (partialRadialShape d l) : ℂ) := by
  have h := partial_radial_angular_factor hd l hl (fun q => (Real.exp (-q) : ℂ))
  rw [partial_radial_gaussian_integral] at h
  have he : (fun v : constrainedPlane d =>
      (partialPlaneVandermonde d l hl v : ℂ) * (Real.exp (-‖v‖ ^ 2) : ℂ)) =
      (fun v => (partialGaussianWeight d l hl v : ℂ)) := by
    funext v
    simp only [partialGaussianWeight, Complex.ofReal_mul]
    ring
  rw [he] at h
  have hi : (∫ v : constrainedPlane d, (partialGaussianWeight d l hl v : ℂ) ∂independentMeasure d) =
      ((∫ v : constrainedPlane d, partialGaussianWeight d l hl v ∂independentMeasure d : ℝ) : ℂ) := integral_ofReal
  rw [hi, partial_gaussian_period] at h
  have hΓ : (Real.Gamma (partialRadialShape d l) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.Gamma_pos_of_pos (partialRadialShape_pos d l)).ne'
  apply (eq_div_iff hΓ).mpr
  linear_combination 2 * h.symm

theorem partial_vandermonde_radial_integral {d : ℕ} (hd : 0 < d)
    (l : ℕ) (hl : l ≤ d + 1) (f : ℝ → ℂ) :
    (∫ v : constrainedPlane d, (partialPlaneVandermonde d l hl v : ℂ) * f (‖v‖ ^ 2)
      ∂independentMeasure d) =
      (2 * (partialGaussianConstant d l : ℂ) / (Real.Gamma (partialRadialShape d l) : ℂ)) *
        ∫ r in Ioi (0 : ℝ), (r : ℂ) ^ partialRadialPower d l * f (r ^ 2) := by
  rw [partial_radial_angular_factor hd l hl f, partialAngularIntegral_eq hd l hl]

end
end BoundaryJets.Appendix
