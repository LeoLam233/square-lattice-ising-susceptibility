import IsingCommon.UISDCLocalFourthExponential

/-! Every positive integrable radial beta weight has the original
Vandermonde-squared angular law. The radial integral cancels in the ratio
for arbitrary angular tests, including indicators. -/
namespace LinIsing.UISDC.Fourth
noncomputable section
open MeasureTheory Set Metric Filter IsingBulk.AnisoF002.NegativeHT.Angular
open scoped BigOperators ENNReal

def angularLift {d : ℕ} (φ : AngularSphere d → ℝ) (x : constrainedPlane d) : ℝ :=
  if hx : x=0 then 0 else φ ((homeomorphUnitSphereProd (constrainedPlane d)) ⟨x,hx⟩).1

theorem angularLift_on_ray {d : ℕ} (φ : AngularSphere d → ℝ) (θ : AngularSphere d) (r : Ioi (0:ℝ)) :
    angularLift φ (r.val • θ.val)=φ θ := by
  have h : r.val • θ.val≠0 := norm_pos_iff.mp ((norm_radius r θ).symm ▸ r.property)
  let e := homeomorphUnitSphereProd (constrainedPlane d)
  simp only [angularLift,h,dite_false]
  have he : (⟨r.val • θ.val,h⟩ : ({0}ᶜ : Set (constrainedPlane d)))=e.symm (θ,r) := rfl
  change φ (e _).1=_
  rw [he,e.apply_symm_apply]

def positiveRadialDensity (d : ℕ) (w : ℝ → ℝ) (r : Ioi (0:ℝ)) : ℝ := w r.val*r.val^(2*(d+1).choose 2)

theorem radial_test_factorization {d : ℕ} (hd : 0<d) (w : ℝ→ℝ) (φ : AngularSphere d → ℝ) :
    (∫ x : constrainedPlane d,w ‖x‖*planeVandermonde x*angularLift φ x ∂independentMeasure d)=
      (∫ θ : AngularSphere d,planeVandermonde θ.val*φ θ ∂angularSurface d)*
      (∫ r,positiveRadialDensity d w r ∂Measure.volumeIoiPow (d-1)) := by
  apply separated_integral hd
  intro θ r
  simp only [norm_radius,planeVandermonde_scaling,angularLift_on_ray,positiveRadialDensity]
  ring

theorem angular_test_normalization {d : ℕ} (φ : AngularSphere d → ℝ) :
    (∫ θ,φ θ ∂angularLaw d)=
      (∫ θ,planeVandermonde θ.val*φ θ ∂angularSurface d)/(∫ θ,angularWeight θ ∂angularSurface d) := by
  have he : angularWeighted d univ=ENNReal.ofReal (∫ θ,angularWeight θ ∂angularSurface d) := by
    unfold angularWeighted
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
      ofReal_integral_eq_lintegral_ofReal (angularWeight_integrable d) (Eventually.of_forall angularWeight_nonneg)]
  rw [angularLaw,integral_smul_measure,he,ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (integral_nonneg angularWeight_nonneg),angularWeighted,
    integral_withDensity_eq_integral_toReal_smul ((continuous_angularWeight d).measurable.ennreal_ofReal)
      (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  simp_rw [ENNReal.toReal_ofReal (angularWeight_nonneg _),smul_eq_mul]
  change _ * (∫ θ,planeVandermonde θ.val*φ θ ∂angularSurface d)=_
  rw [div_eq_inv_mul]

theorem radial_mass_pos {d : ℕ} {w : ℝ→ℝ} (hw : ∀ r>0,0<w r)
    (hi : Integrable (positiveRadialDensity d w) (Measure.volumeIoiPow (d-1))) :
    0<∫ r,positiveRadialDensity d w r ∂Measure.volumeIoiPow (d-1) := by
  have hpos (r : Ioi (0:ℝ)) : 0<positiveRadialDensity d w r := mul_pos (hw r.val r.property) (pow_pos r.property _)
  have hs : Function.support (positiveRadialDensity d w)=univ := Set.eq_univ_of_forall (fun r => (hpos r).ne')
  rw [integral_pos_iff_support_of_nonneg (fun r => (hpos r).le) hi,hs]
  let u : Ioi (0:ℝ) := ⟨1,by norm_num⟩
  apply lt_of_lt_of_le (b:=(Measure.volumeIoiPow (d-1)) (Iio u)) _ (measure_mono (subset_univ _))
  rw [Measure.volumeIoiPow_apply_Iio,ENNReal.ofReal_pos]
  exact div_pos (pow_pos u.property _) (by positivity)

theorem every_positive_radial_law {d : ℕ} (hd : 0<d) (w : ℝ→ℝ) (hw : ∀ r>0,0<w r)
    (hi : Integrable (positiveRadialDensity d w) (Measure.volumeIoiPow (d-1))) (φ : AngularSphere d → ℝ) :
    (∫ x : constrainedPlane d,w ‖x‖*planeVandermonde x*angularLift φ x ∂independentMeasure d)/
    (∫ x : constrainedPlane d,w ‖x‖*planeVandermonde x ∂independentMeasure d)=
      ∫ θ,φ θ ∂angularLaw d := by
  have hden : (∫ x : constrainedPlane d,w ‖x‖*planeVandermonde x ∂independentMeasure d)=
      (∫ θ : AngularSphere d,angularWeight θ ∂angularSurface d)*
        (∫ r,positiveRadialDensity d w r ∂Measure.volumeIoiPow (d-1)) := by
    apply separated_integral hd
    intro θ r
    simp only [positiveRadialDensity,angularWeight,planeVandermonde_scaling,norm_radius]
    ring
  rw [radial_test_factorization hd,hden,angular_test_normalization]
  exact mul_div_mul_right _ _ (radial_mass_pos hw hi).ne'

theorem manuscript_fourth_moment {δ : ℝ} (hδ : 0<δ) :
    (∃ C>0,∀ d : ℕ,2≤d →
      (∫ θ : AngularSphere d,(1+W θ)*Real.exp (δ*W θ) ∂angularLaw d)≤C) ∧
    (∀ d : ℕ,2≤d → ∀ w : ℝ→ℝ,(∀ r>0,0<w r) →
      Integrable (positiveRadialDensity d w) (Measure.volumeIoiPow (d-1)) → ∀ φ : AngularSphere d→ℝ,
      (∫ x : constrainedPlane d,w ‖x‖*planeVandermonde x*angularLift φ x ∂independentMeasure d)/
      (∫ x : constrainedPlane d,w ‖x‖*planeVandermonde x ∂independentMeasure d)=∫ θ,φ θ ∂angularLaw d) :=
  ⟨manuscript_exponential_moment hδ,fun _ hd _ hw hi φ => every_positive_radial_law (by omega) _ hw hi φ⟩

end
end LinIsing.UISDC.Fourth
