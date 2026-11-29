import IsingCommon.UISDCLocalPhaseEstimates

/-! The scalar phase and its nonzero normal derivative are realized
by the original B chart and the physical continuation of arcosh. -/
namespace LinIsing.UISDC.Negative
noncomputable section
open Set Filter Complex Metric
open scoped Topology BigOperators

def physicalScalar {s : ℕ} (F : Family s) (η : Fin s→ℂ) (x : ℂ × ℂ) : ℂ :=
  edgeDispersion (phase F) (fun z => F.chart z η) x.1 x.2

theorem physical_scalar_origin {s : ℕ} {F : Family s} (hF : Admissible F) {η : Fin s→ℂ} (hη : η∈parameterSet F) :
    AnalyticAt ℂ (physicalScalar F η) (0,0) ∧
    fderiv ℂ (physicalScalar F η) (0,0) (1,0)= -I*F.chart 0 η/(Real.sin (phase F):ℂ) := by
  let φ := phase F
  let B := fun z : ℂ => F.chart z η
  let b : ℂ := Real.cos φ
  let g := physicalScalar F η
  let W := fun p : ℂ × ℂ => edgeSpectral φ B p.1 p.2
  have hφ := admissible_phase_bounds hF
  have hB := admissible_chart_analytic hF hη
  have hW : AnalyticAt ℂ W (0,0) := analyticAt_const.add
    ((hB.comp_of_eq (f:=Prod.fst) analyticAt_fst rfl).mul ((analyticAt_fst.sub analyticAt_const).add
      (Complex.analyticAt_cos.comp analyticAt_snd)))
  have hW0 : W (0,0)=b := by simp [W,edgeSpectral,b]
  have hg : AnalyticAt ℂ g (0,0) := (arcoshLift_analytic_at_angle hφ.1 hφ.2).comp_of_eq (f:=W) hW hW0
  have ht : HasDerivAt (fun z : ℂ => W (z,0)) (B 0) 0 := by
    have H := ((hB.differentiableAt.hasDerivAt.mul (hasDerivAt_id' (0:ℂ))).const_add b)
    simpa [Function.comp_def,W,edgeSpectral,B,b] using H
  have hd := (arcoshLift_derivatives hφ.1 hφ.2).1.comp_of_eq (0:ℂ) ht hW0.symm
  have hcomp := hg.differentiableAt.hasFDerivAt.comp_hasDerivAt (f:=fun z : ℂ => (z,(0:ℂ))) (0:ℂ) ((hasDerivAt_id' (0:ℂ)).prodMk (hasDerivAt_const (0:ℂ) (0:ℂ)))
  refine ⟨hg,?_⟩
  change fderiv ℂ g (0,0) (1,0)=_
  exact (hcomp.unique hd).trans (by dsimp [B];ring)

theorem physical_origin_slope_ne {s : ℕ} {F : Family s} (hF : Admissible F) {η : Fin s→ℂ} (hη : η∈parameterSet F) :
    fderiv ℂ (physicalScalar F η) (0,0) (1,0)≠0 := by
  rw [(physical_scalar_origin hF hη).2]
  exact div_ne_zero (mul_ne_zero (neg_ne_zero.mpr I_ne_zero) (slitPlane_ne_zero (admissible_chart_slit hF hη)))
    (ofReal_ne_zero.mpr (admissible_sine_pos hF).ne')

theorem physical_scalar_center {s : ℕ} {F : Family s} (hF : Admissible F) (η : Fin s→ℂ) (n : ℕ) :
    physicalScalar F η ((tau n:ℂ),((Real.pi/(n:ℝ):ℝ):ℂ))=(phase F:ℂ)*I := by
  unfold physicalScalar edgeDispersion
  rw [spectral_center,arcoshLift_at_angle (admissible_phase_bounds hF).1 (admissible_phase_bounds hF).2]

end
end LinIsing.UISDC.Negative
