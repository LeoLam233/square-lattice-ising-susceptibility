import IsingCommon.UISDCLocalFourthBallFlux

/-! Genuine polar decomposition of independent-coordinate Haar measure
and its explicit radial monomials on the true unit ball. -/
namespace LinIsing.UISDC.Fourth
noncomputable section
open MeasureTheory Set Metric Filter IsingBulk.AnisoF002.NegativeHT.Angular
open scoped ENNReal BigOperators

theorem separated_integral {d : ℕ} (hd : 0<d) (f : constrainedPlane d → ℝ)
    (a : AngularSphere d → ℝ) (g : Ioi (0:ℝ) → ℝ)
    (h : ∀ θ : AngularSphere d,∀ r : Ioi (0:ℝ),f (r.val • θ.val)=a θ*g r) :
    (∫ x,f x ∂independentMeasure d)=(∫ θ,a θ ∂angularSurface d)*(∫ r,g r ∂Measure.volumeIoiPow (d-1)) := by
  obtain ⟨v,hv,_⟩ := exists_planeVandermonde_pos hd
  let : Nontrivial (constrainedPlane d) := ⟨⟨v,0,hv⟩⟩
  let e := homeomorphUnitSphereProd (constrainedPlane d)
  let F := fun z : AngularSphere d × Ioi (0:ℝ) => a z.1*g z.2
  have hp : MeasurePreserving e ((independentMeasure d).comap Subtype.val)
      ((angularSurface d).prod (Measure.volumeIoiPow (d-1))) := by
    simpa only [e,angularSurface,constrained_finrank] using
      (independentMeasure d).measurePreserving_homeomorphUnitSphereProd
  calc
    _ = ∫ x : ({0}ᶜ : Set (constrainedPlane d)),f x.val ∂(independentMeasure d).comap Subtype.val := by
      rw [integral_subtype_comap (measurableSet_singleton _).compl f,restrict_compl_singleton]
    _ = ∫ x : ({0}ᶜ : Set (constrainedPlane d)),F (e x) ∂(independentMeasure d).comap Subtype.val := by
      apply integral_congr_ae
      exact Eventually.of_forall fun x => by dsimp only [F]; rw [←h (e x).1 (e x).2]; exact congrArg f (congrArg Subtype.val (e.symm_apply_apply x)).symm
    _ = ∫ z,F z ∂((angularSurface d).prod (Measure.volumeIoiPow (d-1))) :=
      hp.integral_comp e.measurableEmbedding F
    _ = _ := integral_prod_mul a g

def unitRadialPower (k : ℕ) (r : Ioi (0:ℝ)) : ℝ := if r.val<1 then r.val^k else 0

theorem unitRadialPower_int (t k : ℕ) : Integrable (unitRadialPower k) (Measure.volumeIoiPow t) := by
  let one : Ioi (0:ℝ) := ⟨1,by norm_num⟩
  have he : unitRadialPower k=(Iio one).indicator (fun r => r.val^k) := rfl
  rw [he,integrable_indicator_iff measurableSet_Iio]
  have hm : Measure.volumeIoiPow t (Iio one)≠⊤ := by rw [Measure.volumeIoiPow_apply_Iio];simp
  apply (integrableOn_const (C:=(1:ℝ)) hm).mono' (by fun_prop)
  filter_upwards [ae_restrict_mem (μ:=Measure.volumeIoiPow t) (s:=Iio one) measurableSet_Iio] with r hr
  rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg r.property.le _)]
  exact pow_le_one₀ r.property.le (le_of_lt hr)

theorem unitRadialPower_integral (t k : ℕ) :
    (∫ r,unitRadialPower k r ∂Measure.volumeIoiPow t)=1/((t+k+1:ℕ):ℝ) := by
  rw [Measure.volumeIoiPow,integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  let f := (Iio (1:ℝ)).indicator (fun x => x^(t+k))
  have he (r : Ioi (0:ℝ)) : (ENNReal.ofReal (r.val^t)).toReal • unitRadialPower k r = f r.val := by
    rw [ENNReal.toReal_ofReal (pow_nonneg r.property.le _),smul_eq_mul]
    by_cases hr : r.val<1
    · simp [f,unitRadialPower,hr,pow_add]
    · simp [f,unitRadialPower,hr]
  simp_rw [he]
  rw [integral_subtype_comap measurableSet_Ioi f]
  unfold f
  rw [setIntegral_indicator measurableSet_Iio,Ioi_inter_Iio,Measure.restrict_congr_set Ioo_ae_eq_Ioc,
    ←intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1)]
  simp [integral_pow]

end
end LinIsing.UISDC.Fourth
