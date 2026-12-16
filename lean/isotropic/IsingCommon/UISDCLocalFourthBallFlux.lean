import IsingCommon.UISDCLocalFourthBallCutoff

/-! Directional integration by parts on H0, summed over an orthonormal
basis. The compact radial weight is supported on the actual unit ball. -/
namespace LinIsing.UISDC.Fourth
noncomputable section
open MeasureTheory Set IsingBulk.AnisoF002.NegativeHT.Angular
open scoped BigOperators

theorem divergence_in_basis {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}
    (b : OrthonormalBasis ι ℝ (constrainedPlane d)) (F : constrainedPlane d → constrainedPlane d)
    (x : constrainedPlane d) :
    divergence F x=∑ i,inner ℝ (b i) (fderiv ℝ F x (b i)) := by
  rw [divergence,LinearMap.trace_eq_matrix_trace ℝ b.toBasis]
  simp only [Matrix.trace,Matrix.diag,LinearMap.toMatrix_apply,b.coe_toBasis_repr_apply,b.coe_toBasis,
    b.repr_apply_apply,ContinuousLinearMap.coe_coe]

theorem component_fderiv {d : ℕ} {F : constrainedPlane d → constrainedPlane d}
    (hF : ContDiff ℝ 1 F) (v x t : constrainedPlane d) :
    fderiv ℝ (fun y => inner ℝ v (F y)) x t=inner ℝ v (fderiv ℝ F x t) := by
  have h := ((innerSL ℝ v).hasFDerivAt (x:=F x)).comp x ((hF.differentiable one_ne_zero x).hasFDerivAt)
  exact congrArg (fun L : constrainedPlane d →L[ℝ] ℝ => L t) h.fderiv

private theorem component_df_continuous {d : ℕ} {F : constrainedPlane d → constrainedPlane d}
    (hF : ContDiff ℝ 1 F) (v : constrainedPlane d) :
    Continuous (fun x => inner ℝ v (fderiv ℝ F x v)) :=
  (innerSL ℝ v).continuous.comp ((hF.continuous_fderiv one_ne_zero).clm_apply continuous_const)

private theorem component_ibp {d : ℕ} {F : constrainedPlane d → constrainedPlane d}
    (hF : ContDiff ℝ 1 F) (v : constrainedPlane d) :
    (∫ x,ballCutoff x*inner ℝ v (fderiv ℝ F x v) ∂independentMeasure d)=
    ∫ x,(4*ballFactor x)*(inner ℝ x v*inner ℝ v (F x)) ∂independentMeasure d := by
  let g := fun y => inner ℝ v (F y)
  have hg : ContDiff ℝ 1 g := (innerSL ℝ v).contDiff.comp hF
  have ht : ∀ x,fderiv ℝ g x v=inner ℝ v (fderiv ℝ F x v) := fun _ => component_fderiv hF _ _ _
  have hL : Integrable (fun x => ballCutoff x * fderiv ℝ g x v) (independentMeasure d) := by
    simp_rw [ht]
    exact integrable_unit_support ((continuous_ballCutoff d).mul (component_df_continuous hF v))
      (fun x hx => by rw [ballCutoff_zero hx,zero_mul])
  have hR : Integrable (fun x => fderiv ℝ ballCutoff x v * g x) (independentMeasure d) := by
    simp_rw [ballCutoff_fderiv_apply]
    exact integrable_unit_support (by fun_prop (disch := exact hg.continuous))
      (fun x hx => by rw [ballFactor_zero hx];ring)
  have hP : Integrable (fun x => ballCutoff x*g x) (independentMeasure d) :=
    integrable_unit_support ((continuous_ballCutoff d).mul hg.continuous) (fun x hx => by rw [ballCutoff_zero hx,zero_mul])
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable hR hL hP
    (fun x _ => (ballCutoff_hasFDerivAt x).differentiableAt) (fun x _ => hg.differentiable one_ne_zero x)
  simp_rw [ht,ballCutoff_fderiv_apply] at h
  rw [h,←integral_neg]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun _ => by dsimp [g];ring)

theorem unit_ball_weighted_divergence {d : ℕ} {F : constrainedPlane d → constrainedPlane d}
    (hF : ContDiff ℝ 1 F) :
    (∫ x,ballCutoff x*divergence F x ∂independentMeasure d)=
      ∫ x,4*ballFactor x*inner ℝ x (F x) ∂independentMeasure d := by
  let b := stdOrthonormalBasis ℝ (constrainedPlane d)
  have hL (i) : Integrable (fun x => ballCutoff x*inner ℝ (b i) (fderiv ℝ F x (b i))) (independentMeasure d) :=
    integrable_unit_support ((continuous_ballCutoff d).mul (component_df_continuous hF (b i)))
      (fun x hx => by rw [ballCutoff_zero hx,zero_mul])
  have hR (i) : Integrable (fun x => 4*ballFactor x*(inner ℝ x (b i)*inner ℝ (b i) (F x))) (independentMeasure d) :=
    integrable_unit_support (by fun_prop (disch := exact hF.continuous)) (fun x hx => by rw [ballFactor_zero hx];ring)
  simp_rw [divergence_in_basis b F,Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ => hL i)]
  simp_rw [component_ibp hF]
  rw [←integral_finsetSum _ (fun i _ => hR i)]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => by dsimp only; rw [←Finset.mul_sum,b.sum_inner_mul_inner]

end
end LinIsing.UISDC.Fourth
