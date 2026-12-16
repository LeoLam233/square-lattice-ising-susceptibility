import IsingCommon.UISDCEqualProofSharpManuscript

/-! UISDC 2083–2097. Reapply the common-half-plane theorem with z mapping to i*z exactly, using the same original angular measure and complex chart. -/
namespace LinIsing.UISDC.Radial.Chart
noncomputable section
open Set Filter Complex Metric MeasureTheory Asymptotics
open IsingBulk.AnisoF002.NegativeHT IsingBulk.AnisoF002.NegativeHT.Angular
open IsingBulk.AnisoF002.Isotropic IsingBulk.AnisoF002.RegularTail
open BoundaryJets.Appendix BoundaryJets.Appendix.CommonHalfPlaneBeta
open IsingManuscript.UISDC
open scoped Topology BigOperators
set_option maxHeartbeats 1500000

def verticalPoint {n : ℕ} (p : ℂ × zeroSumDisplacements n) : ISO.ChartParam n := (I*p.1,p.2.1)

def verticalA {n : ℕ} (σ : ISO.Sign) (x q : ℝ) (p : ℂ × zeroSumDisplacements n) := ISO.chartB σ x q 1 (verticalPoint p)
def verticalD {n : ℕ} (σ : ISO.Sign) (x q : ℝ) (p : ℂ × zeroSumDisplacements n) := ISO.chartD σ x q 1 (verticalPoint p)

theorem vertical_chart_analytic (n : ℕ) : AnalyticAt ℂ (verticalPoint (n:=n)) 0 :=
  (analyticAt_const.mul analyticAt_fst).prod (((zeroSumDisplacements n).subtypeL.analyticAt _).comp analyticAt_snd)

theorem verticalDenominator {m : ℕ} {σ : ISO.Sign} {x q : ℝ}
    (hx : 0<x) (hx' : x<2) (hc : ISO.isCollision σ x (m+1) q) :
    let n:=m+1
    let d:=-I*(n:ℂ)/(Real.sin (ISO.boundaryPhase x q):ℂ)
    let h:=I*(ISO.phaseCurvature x q:ℂ)/2
    (fun p => verticalD σ x q p-d*I*p.1-h*planeCollisionQuadratic m p.2)
      =O[𝓝 0] (fun p : ℂ × zeroSumDisplacements n => ‖p.1‖^2+‖p.2‖^3) := by
  intro n d h
  let F:=ISO.chartD (n:=n) σ x q 1
  obtain ⟨p,hp⟩:=ISO.chartD_analytic (n:=n) σ 1 hx hx' hc.1
  obtain ⟨C,hC,herr⟩:=joint_chart_remainder hp
  have hD0 : F 0=0 := by
    simpa [F,ISO.chartD,ISO.collisionDenominatorOnAxis] using (ISO.collisionDenominator_axis_jet
      (Nat.zero_lt_succ m) hx hx' hc).1
  have hmap : Tendsto (verticalPoint (n:=n)) (𝓝 0) (𝓝 0):=by
    simpa only [verticalPoint,Prod.fst_zero,mul_zero,Prod.snd_zero,ZeroMemClass.coe_zero,Prod.mk_zero_zero] using
      (vertical_chart_analytic n).continuousAt.tendsto
  have hlinear (w : ISO.ChartParam n) : p 1 (fun _ => w)=fderiv ℂ F 0 w := by
    rw [hp.fderiv_eq,continuousMultilinearCurryFin1_apply,Fin.snoc_zero]
  apply IsBigO.of_bound C
  filter_upwards [hmap.eventually herr] with t H
  let v:=verticalPoint t
  obtain ⟨hc₁,hc₂⟩:=complex_tangent_taylor hp hx hx' hc t.2
  have hE := ISO.energy_taylor_coeff 1 hp (Nat.zero_lt_succ m) hx hx' hc v.1
  have he : p 1 (fun _ => v)=d*v.1 := by
    calc
      _ = fderiv ℂ F 0 v := hlinear v
      _ = fderiv ℂ F 0 ((v.1,(0:Fin n→ℂ))+(0,t.2.1)) := congrArg (fderiv ℂ F 0)
        (show v=(v.1,(0:Fin n→ℂ))+(0,t.2.1) by ext <;> simp [v,verticalPoint])
      _ = _ := by rw [map_add,←hlinear,←hlinear,hE,hc₁,add_zero]
  have hq : p 2 (fun _ => ((0:ℂ),v.2))=h*planeCollisionQuadratic m t.2 := hc₂
  have hsum : ∑ i,v.2 i=0 := by
    have hs:=t.2.property
    change angleSum n t.2.1=0 at hs
    change ∑ i,t.2.1 i=0
    simpa only [angleSum_apply] using hs
  specialize H hsum
  have HH : ‖F v-d*v.1-h*planeCollisionQuadratic m t.2‖≤
      C*(‖v.1‖^2+‖t.2‖^3) := by
    change ‖F v-F 0-p 1 (fun _=>v)-p 2 (fun _=>(0,v.2))‖≤
      C*(‖v.1‖^2+‖t.2‖^3) at H
    rw [hD0,sub_zero,he,hq] at H
    exact H
  change ‖F v-d*I*t.1-h*planeCollisionQuadratic m t.2‖≤C*‖‖t.1‖^2+‖t.2‖^3‖
  rw [Real.norm_of_nonneg (by positivity)]
  simpa only [v,verticalPoint,Prod.fst,norm_mul,norm_I,one_mul,mul_assoc] using HH

theorem literal_vertical_chart (m : ℕ) (σ : ISO.Sign) (x q : ℝ) (z : ℂ) {R : ℝ} (hR : 0<R) :
    ISO.localChartIntegral m σ x q 1 R (I*z)=
      LocalPeriod.literalPeriod m (verticalA σ x q) (verticalD σ x q) (radialChartCutoff m R) z := by
  let F := ISO.weightedChartKernel (m:=m) σ x q 1 R (I*z)
  have hs (y : Fin m → ℝ) (hy : y∉ISO.chartWindow m R) : F y=0 := by
    have hr : R≤ISO.chartRadius 0 y := by rw [ISO.chartRadius_zero];exact (lt_of_not_ge (fun h => hy (ISO.chartWindow_mem.mpr h))).le
    simp [F,ISO.weightedChartKernel,ISO.collisionCutoff_outside hR hr]
  rw [ISO.localChartIntegral,setIntegral_eq_integral_of_forall_compl_eq_zero hs]
  apply integral_congr_ae
  refine Eventually.of_forall fun y => ?_
  simp only [F,ISO.weightedChartKernel,radialChartCutoff,
    LinearEquiv.symm_apply_apply, two_chart_vandermondes,verticalA,verticalD,verticalPoint]
  change _=(ISO.collisionCutoff 0 R y:ℂ)*((LocalPeriod.literalVandermonde m y:ℂ)*
    ISO.chartB σ x q 1 (I*z,ISO.complexTangent (ISO.independentAngles y))/
    ISO.chartD σ x q 1 (I*z,ISO.complexTangent (ISO.independentAngles y)))
  ring

theorem original_vertical_point_top {m : ℕ} (hm : 0<m) {x q : ℝ} {σ : ISO.Sign}
    (hx : 0<x) (hx' : x<2) (hc : ISO.isCollision σ x (m+1) q) :
    let n:=m+1
    let ψ:=ISO.boundaryPhase x q
    let X:=x*(1-Real.cos q*Real.cos ψ)
    let k:=radialDerivativeOrder n
    let ν:=(k:ℝ)+1-Negative.alpha n
    ∀ᶠ R in 𝓝[>] (0:ℝ),
      let f:=fun z : ℂ => ISO.localChartIntegral m σ x q 1 R (I*z)
      ((fun e : ℝ => iteratedDeriv k f (e:ℂ)-energyChartAmplitude n (Real.pi/6) X/(e^ν:ℝ))
        =O[𝓝[>] 0] (fun e => if ν=1 then 1+|Real.log e| else (1:ℝ))) ∧
      ∀ j<k,(fun e : ℝ => iteratedDeriv j f (e:ℂ))=O[𝓝[>] 0]
        (fun e => if ν=1 ∧ j+1=k then 1+|Real.log e| else (1:ℝ)) := by
  intro n ψ X k ν
  let θ:=Real.pi/6
  have hθ : 0<Real.sin θ:=by simp [θ,Real.sin_pi_div_six]
  obtain ⟨hψ0,hψπ,_⟩:=ISO.interior_phase hx hx' hc.1
  have hψ : 0<Real.sin ψ := Real.sin_pos_of_pos_of_lt_pi hψ0 hψπ
  let d:=2*(n:ℝ)*Real.sin θ/Real.sin ψ
  let b:=2*(Real.sin ψ)^3
  let h:= -I*(X:ℂ)/(b:ℂ)
  have hnr : 0<(n:ℝ) := by dsimp [n];positivity
  have hd : 0<d := by dsimp [d];positivity
  have hb : 0<b := by dsimp [b];positivity
  have hcost := strict_cos_bounds hψ0 hψπ
  have hbnd : Real.cos q*Real.cos ψ<1 := (le_abs_self _).trans_lt (by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right (abs_le.mpr ⟨Real.neg_one_le_cos _,Real.cos_le_one _⟩)
      (abs_nonneg _)).trans_lt (by simpa only [one_mul] using abs_lt.mpr hcost))
  have hX : 0<X := mul_pos hx (sub_pos.mpr hbnd)
  have hh₀ : h≠0 := div_ne_zero (mul_ne_zero (neg_ne_zero.mpr I_ne_zero)
    (ofReal_ne_zero.mpr hX.ne')) (ofReal_ne_zero.mpr hb.ne')
  have hplane : InCommonOpenHalfPlane ((d:ℂ)*1) h := by
    have hfac : h= -I*((X/b:ℝ):ℂ) := by simp [h,div_eq_mul_inv,mul_assoc]
    rw [hfac]
    exact radial_imaginary_common hd (div_pos hX hb).ne'
  let A:=verticalA (n:=n) σ x q
  let D:=verticalD (n:=n) σ x q
  have hz : verticalPoint (n:=n) 0=0:=by simp [verticalPoint]
  have hA : AnalyticAt ℂ A 0 ∧ AnalyticAt ℂ D 0:=⟨(ISO.chartB_analytic σ 1 hx hx' hc.1).comp_of_eq (vertical_chart_analytic n) hz,
    (ISO.chartD_analytic σ 1 hx hx' hc.1).comp_of_eq (vertical_chart_analytic n) hz⟩
  have hD : (fun p => D p-(d:ℂ)*p.1-h*planeCollisionQuadratic m p.2)=O[𝓝 0] collisionRemainderWeight := by
    have h₁ : (-I*(n:ℂ)/(Real.sin ψ:ℂ))*I=(d:ℂ):=by
      simp only [d,θ,Real.sin_pi_div_six,ofReal_div,ofReal_mul,ofReal_natCast,ofReal_ofNat,ofReal_one]
      rw [show (-I*(n:ℂ)/(Real.sin ψ:ℂ))*I= -(I^2)*(n:ℂ)/(Real.sin ψ:ℂ) by ring,I_sq]
      ring
    have h₂ : I*(ISO.phaseCurvature x q:ℂ)/2=h := (radial_pole_scales (x:=x) (q:=q) ψ n (exponential_phase_difference θ) rfl).2
    have H:=verticalDenominator hx hx' hc
    dsimp only at H
    rw [h₁,h₂] at H
    apply H.trans
    apply IsBigO.of_bound 1
    filter_upwards with y
    change ‖‖y.1‖^2+‖y.2‖^3‖≤1*‖‖y.1‖^2+‖y.1‖*‖y.2‖+‖y.2‖^3‖
    rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity),one_mul]
    linarith [mul_nonneg (norm_nonneg y.1) (norm_nonneg y.2)]
  obtain ⟨R₀,hR₀,hperiod⟩:=local_period (tau:=1) hm hA.1 hA.2 (ofReal_ne_zero.mpr hd.ne') hh₀ hD hplane
  have hshape:=radial_shape_order hm
  have hν : collisionNu m=ν := by simp only [collisionNu,hshape];rfl
  have hlead : collisionLeadingGamma m k ν (A (0,0)) (d:ℂ) h 1=energyChartAmplitude n (Real.pi/6) X := by
    rw [show A (0,0)=(ISO.centerWeight n ψ:ℂ)*(I^(n^2))⁻¹ from by
      have hcenter:=radial_center_amplitude 1 hx hx' hc
      simpa [A,verticalA,verticalPoint,densityA,chartPoint,radialDisplacement] using hcenter]
    exact original_compatible_leading hm k hθ hψ hX.ne'
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ)),mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hR₀)] with R hR hsmall
  have hR' : 0<R:=hR
  obtain ⟨hχ,hχb,hχ1,hχs⟩:=radial_cutoff_properties m hR'
  obtain ⟨res⟩:=hperiod (radialChartCutoff m R) hχ ⟨1,hχb⟩ hχ1
    (fun v hv => hχs v (fun hmem => hv (closedBall_subset_closedBall hsmall.le hmem)))
  have heq : collisionCutoffIntegral m A D (radialChartCutoff m R)=
      (fun z : ℂ => ISO.localChartIntegral m σ x q 1 R (I*z)) := by
    rw [LocalPeriod.literal_period_value]
    exact funext (fun z => (literal_vertical_chart m σ x q z hR').symm)
  constructor
  · have htop:=res.top_sharp
    rw [heq,hν,hshape.2,hlead] at htop
    simpa only [one_mul] using htop
  · intro j hj
    have hlow:=res.lower_bound j (by simpa only [hshape.2] using hj)
    rw [heq,hν,hshape.2] at hlow
    simpa only [one_mul] using hlow


end
end LinIsing.UISDC.Radial.Chart
