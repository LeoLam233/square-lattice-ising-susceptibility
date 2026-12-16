import IsingCommon.UISDCEqualProofPrimeArithmetic
import IsingCommon.ISOPhysicalCenterPhase
import IsingCommon.UISDCLocalManuscriptCollision
import Mathlib.Analysis.Analytic.CPolynomial
import IsingCommon.UISDCLocalPhysicalDensity
import IsingCommon.ISOChartPieceIntegral

/-! UISDC 1860–1899. The local parameter is z=zeta/zeta_*-1.
The angular Taylor calculation is continued on the complex zero-sum
plane before it is supplied to the literal Appendix A.4. -/
namespace LinIsing.UISDC.Radial.Chart
noncomputable section
open Set Filter Complex Metric MeasureTheory Asymptotics
open IsingBulk.AnisoF002.NegativeHT IsingBulk.AnisoF002.NegativeHT.Angular
open IsingBulk.AnisoF002.Isotropic IsingBulk.AnisoF002.RegularTail
open BoundaryJets.Appendix BoundaryJets.Appendix.CommonHalfPlaneBeta
open scoped Topology BigOperators ComplexConjugate
set_option maxHeartbeats 1500000

def radialDisplacement (ζ z : ℂ) : ℂ := ζ*z-ζ⁻¹*z/(1+z)

theorem radial_energy_exact {ζ z : ℂ} (hz : 1+z≠0) :
    ζ+ζ⁻¹+radialDisplacement ζ z=(1+z)*ζ+((1+z)*ζ)⁻¹ := by
  unfold radialDisplacement
  rw [mul_inv_rev]
  field_simp [hz]
  ring

theorem radial_energy_analytic (ζ : ℂ) : AnalyticAt ℂ (radialDisplacement ζ) 0 := by
  unfold radialDisplacement
  fun_prop (disch := norm_num)

theorem radial_linear_bounds (ζ : ℂ) :
    ∃ C>0,∀ z∈ball (0:ℂ) (1/2),
      ‖radialDisplacement ζ z‖≤C*‖z‖ ∧
      ‖radialDisplacement ζ z-(ζ-ζ⁻¹)*z‖≤C*‖z‖^2 := by
  let C:=1+‖ζ‖+2*‖ζ⁻¹‖
  refine ⟨C,by dsimp [C];positivity,?_⟩
  intro z hz
  have hzn : ‖z‖<1/2 := by simpa only [mem_ball,dist_zero_right] using hz
  have hbefore := norm_sub_le (1+z) z
  simp only [add_sub_cancel_right,norm_one] at hbefore
  have hh : 1/2≤‖1+z‖ := by linarith
  have hpos : 0<‖1+z‖ := by linarith
  have hfac : (‖1+z‖)⁻¹≤2 := by rw [inv_eq_one_div,div_le_iff₀ hpos];linarith
  have hz' := norm_pos_iff.mp hpos
  constructor
  · refine (norm_sub_le _ _).trans ?_
    rw [norm_div,norm_mul,norm_mul,div_eq_mul_inv]
    have hb:=mul_le_mul_of_nonneg_left hfac (mul_nonneg (norm_nonneg ζ⁻¹) (norm_nonneg z))
    dsimp [C]
    nlinarith only [hb,norm_nonneg z]
  · rw [show radialDisplacement ζ z-(ζ-ζ⁻¹)*z=ζ⁻¹*z^2/(1+z) by unfold radialDisplacement;field_simp [hz'];ring,
      norm_div,norm_mul,norm_pow,div_eq_mul_inv]
    refine (mul_le_mul_of_nonneg_left hfac (by positivity)).trans ?_
    dsimp [C]
    nlinarith only [mul_nonneg (add_nonneg zero_le_one (norm_nonneg ζ)) (sq_nonneg ‖z‖)]

theorem complex_tangent_taylor {n : ℕ} {σ : ISO.Sign} {x q : ℝ}
    {p : FormalMultilinearSeries ℂ (ISO.ChartParam n) ℂ} (hp : HasFPowerSeriesAt (ISO.chartD σ x q 1) p 0)
    (hx : 0<x) (hx' : x<2) (hc : ISO.isCollision σ x n q) (w : zeroSumDisplacements n) :
    p 1 (fun _ => (0,w.1))=0 ∧
      p 2 (fun _ => (0,w.1))=I*(ISO.phaseCurvature x q:ℂ)/2*∑ i,(w.1 i)^2 := by
  let r := fun i => (w.1 i).re
  let s := fun i => (w.1 i).im
  let V := fun t : ℂ => fun i => (r i:ℂ)+t*(s i:ℂ)
  let U := fun t : ℂ => ((0:ℂ),V t)
  have hsum : ∑ i,w.1 i=0 := by
    have h:=w.property
    change angleSum n w.1=0 at h
    simpa only [angleSum_apply] using h
  have hr : ∑ i,r i=0 := by simpa [r] using congrArg Complex.re hsum
  have hs : ∑ i,s i=0 := by simpa [s] using congrArg Complex.im hsum
  have hreal (t : ℝ) : ∑ i,(r i+t*s i)=0 := by rw [Finset.sum_add_distrib,←Finset.mul_sum,hr,hs];ring
  have hcast (t : ℝ) : V (t:ℂ)=ISO.complexTangent (fun i => r i+t*s i) := by
    funext i;simp [V,ISO.complexTangent]
  have hU : ∀ t : ℂ,AnalyticAt ℂ U t :=
    fun t => analyticAt_const.prod (analyticAt_pi_iff.mpr fun _ => analyticAt_const.add (analyticAt_id.mul analyticAt_const))
  have hP (k : ℕ) : AnalyticOnNhd ℂ (fun t => p k (fun _ => U t)) univ :=
    fun z _ => (p k).analyticAt.comp (analyticAt_pi_iff.mpr (fun _ => hU z))
  have hg : AnalyticOnNhd ℂ (fun t => I*(ISO.phaseCurvature x q:ℂ)/2*∑ i,(V t i)^2) univ := by
    intro z _
    exact analyticAt_const.mul (Finset.analyticAt_fun_sum _ (fun _ _ =>
      (analyticAt_const.add (analyticAt_id.mul analyticAt_const)).pow 2))
  have hV : V I=w.1 := by
    funext i;simp [V,r,s,mul_comm I]
  have h₁:=IsingBulk.Anisotropic.analytic_eqOn_of_real_interval (hP 1) (g:=fun _ => 0)
    (fun _ _ => analyticAt_const) isPreconnected_univ zero_lt_one (fun _ _ => mem_univ _) (fun t _ => by
      dsimp only [U]
      rw [hcast t]
      exact (ISO.angular_taylor_coeffs 1 hp hx hx' hc _ (hreal t)).1)
  have h₂:=IsingBulk.Anisotropic.analytic_eqOn_of_real_interval (hP 2) hg isPreconnected_univ zero_lt_one
    (fun _ _ => mem_univ _) (fun t _ => by
      dsimp only [U]
      rw [hcast t]
      change p 2 (fun _ => (0,fun i => ((r i+t*s i:ℝ):ℂ)))=_
      rw [(ISO.angular_taylor_coeffs 1 hp hx hx' hc _ (hreal t)).2]
      dsimp only [ISO.complexTangent,ISO.tangentQ]
      simp only [ofReal_mul,ofReal_sum,ofReal_pow,one_pow,mul_one]
      ring)
  exact ⟨by simpa only [U,hV] using h₁ (mem_univ I),by simpa only [U,hV] using h₂ (mem_univ I)⟩

def chartPoint {n : ℕ} (ζ : ℂ) (p : ℂ × zeroSumDisplacements n) : ISO.ChartParam n :=
  (radialDisplacement ζ p.1,p.2.1)

theorem chartPoint_analytic (n : ℕ) (ζ : ℂ) : AnalyticAt ℂ (chartPoint (n:=n) ζ) 0 := by
  have hf : AnalyticAt ℂ (fun z : ℂ × zeroSumDisplacements n => z.1) 0 := analyticAt_fst
  have hs : AnalyticAt ℂ (fun z : ℂ × zeroSumDisplacements n => z.2) 0 := analyticAt_snd
  exact ((radial_energy_analytic ζ).comp_of_eq hf rfl).prod
    (((zeroSumDisplacements n).subtypeL.analyticAt 0).comp_of_eq hs rfl)

def densityA {n : ℕ} (σ : ISO.Sign) (x q : ℝ) (ζ : ℂ) (p : ℂ × zeroSumDisplacements n) : ℂ :=
  ISO.chartB σ x q 1 (chartPoint ζ p)

def denominatorD {n : ℕ} (σ : ISO.Sign) (x q : ℝ) (ζ : ℂ) (p : ℂ × zeroSumDisplacements n) : ℂ :=
  ISO.chartD σ x q 1 (chartPoint ζ p)

theorem local_analytic {n : ℕ} {σ : ISO.Sign} {x q : ℝ} (ζ : ℂ)
    (hx : 0<x) (hx' : x<2) (hc : ISO.isCollision σ x n q) :
    AnalyticAt ℂ (densityA (n:=n) σ x q ζ) 0 ∧ AnalyticAt ℂ (denominatorD (n:=n) σ x q ζ) 0 := by
  have h0 : chartPoint (n:=n) ζ 0=0 := by simp [chartPoint,radialDisplacement]
  exact ⟨(ISO.chartB_analytic σ 1 hx hx' hc.1).comp_of_eq (chartPoint_analytic n ζ) h0,
    (ISO.chartD_analytic σ 1 hx hx' hc.1).comp_of_eq (chartPoint_analytic n ζ) h0⟩

theorem complex_radial_denominator {m : ℕ} {σ : ISO.Sign} {x q : ℝ} (ζ : ℂ)
    (hx : 0<x) (hx' : x<2) (hc : ISO.isCollision σ x (m+1) q) :
    let n:=m+1
    let d := -I*(n:ℂ)/(Real.sin (ISO.boundaryPhase x q):ℂ)
    let h := I*(ISO.phaseCurvature x q:ℂ)/2
    (fun p => denominatorD σ x q ζ p-d*(ζ-ζ⁻¹)*p.1-h*planeCollisionQuadratic m p.2)
      =O[𝓝 0] collisionRemainderWeight := by
  intro n d h
  let F:=ISO.chartD (n:=n) σ x q 1
  obtain ⟨p,hp⟩:=ISO.chartD_analytic (n:=n) σ 1 hx hx' hc.1
  obtain ⟨C,hC,herr⟩:=ISO.taylor_mixed_uniform hp
  obtain ⟨K,hK,hdisp⟩:=radial_linear_bounds ζ
  have hD0 : F 0=0 := by
    simpa [F,ISO.chartD,ISO.collisionDenominatorOnAxis] using (ISO.collisionDenominator_axis_jet
      (Nat.zero_lt_succ m) hx hx' hc).1
  have hmap : Tendsto (chartPoint (n:=n) ζ) (𝓝 0) (𝓝 0) := by
    have h₀ : chartPoint (n:=n) ζ 0=0 := by simp [chartPoint,radialDisplacement]
    exact h₀ ▸ (chartPoint_analytic n ζ).continuousAt.tendsto
  have hlinear (w : ISO.ChartParam n) : p 1 (fun _ => w)=fderiv ℂ F 0 w := by
    rw [hp.fderiv_eq,continuousMultilinearCurryFin1_apply,Fin.snoc_zero]
  apply IsBigO.of_bound (C*(K^2+K+1)+‖d‖*K)
  have hfst : Tendsto (fun t : ℂ × zeroSumDisplacements n => t.1) (𝓝 0) (𝓝 0) :=
    continuous_fst.continuousAt.tendsto
  filter_upwards [hmap.eventually herr,hfst.eventually (ball_mem_nhds 0 (by norm_num : (0:ℝ)<1/2))] with t H ht
  let v := chartPoint ζ t
  obtain ⟨hc₁,hc₂⟩:=complex_tangent_taylor hp hx hx' hc t.2
  have hE := ISO.energy_taylor_coeff 1 hp (Nat.zero_lt_succ m) hx hx' hc v.1
  have he : p 1 (fun _ => v)=d*v.1 := by
    calc
      _ = fderiv ℂ F 0 v := hlinear v
      _ = fderiv ℂ F 0 ((v.1,(0:Fin n→ℂ))+(0,t.2.1)) := congrArg (fderiv ℂ F 0)
        (show v=(v.1,(0:Fin n→ℂ))+(0,t.2.1) by ext <;> simp [v,chartPoint])
      _ = _ := by rw [map_add,←hlinear,←hlinear,hE,hc₁,add_zero]
  have hq : p 2 (fun _ => ((0:ℂ),v.2))=h*planeCollisionQuadratic m t.2 := hc₂
  have HH : ‖F v-d*v.1-h*planeCollisionQuadratic m t.2‖≤
      C*(‖v.1‖^2+‖v.1‖*‖t.2‖+‖t.2‖^3) := by
    change ‖F v-F 0-p 1 (fun _=>v)-p 2 (fun _=>(0,v.2))‖≤
      C*(‖v.1‖^2+‖v.1‖*‖t.2‖+‖t.2‖^3) at H
    rw [hD0,sub_zero,he,hq] at H
    exact H
  have hg := hdisp t.1 ht
  have hdz : ‖d*(v.1-(ζ-ζ⁻¹)*t.1)‖≤‖d‖*(K*‖t.1‖^2) := by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left hg.2 (norm_nonneg d)
  have hb := (norm_add_le (F v-d*v.1-h*planeCollisionQuadratic m t.2) (d*(v.1-(ζ-ζ⁻¹)*t.1))).trans
    (add_le_add HH hdz)
  have hz := pow_le_pow_left₀ (norm_nonneg _) hg.1 2
  have hw := mul_le_mul_of_nonneg_right hg.1 (norm_nonneg t.2)
  have hR : 0≤collisionRemainderWeight t := by unfold collisionRemainderWeight;positivity
  rw [show denominatorD σ x q ζ t-d*(ζ-ζ⁻¹)*t.1-h*planeCollisionQuadratic m t.2=
       (F v-d*v.1-h*planeCollisionQuadratic m t.2)+(d*(v.1-(ζ-ζ⁻¹)*t.1)) by change F v-_-_=_;ring,
      Real.norm_eq_abs,abs_of_nonneg hR]
  apply hb.trans
  change _≤(C*(K^2+K+1)+‖d‖*K)*(‖t.1‖^2+‖t.1‖*‖t.2‖+‖t.2‖^3)
  dsimp only [v,chartPoint]
  nlinarith [mul_le_mul_of_nonneg_left (add_le_add hz hw) hC.le,
    mul_nonneg (by positivity : 0≤C*(K+1)) (sq_nonneg ‖t.1‖),
    mul_nonneg (by positivity : 0≤C*(K^2+1)+‖d‖*K) (mul_nonneg (norm_nonneg t.1) (norm_nonneg t.2)),
    mul_nonneg (by positivity : 0≤C*(K^2+K)+‖d‖*K) (pow_nonneg (norm_nonneg t.2) 3)]

end
end LinIsing.UISDC.Radial.Chart

/-! UISDC 1838–1855, 1874–1900. The full constrained Gaussian,
unrotated angular numerator, and compatible principal curvature power. -/
namespace LinIsing.UISDC.Radial.Chart
noncomputable section
open Set Filter Complex Metric MeasureTheory Asymptotics
open IsingBulk.AnisoF002.NegativeHT IsingBulk.AnisoF002.NegativeHT.Angular
open IsingBulk.AnisoF002.Isotropic IsingBulk.AnisoF002.RegularTail
open BoundaryJets.Appendix BoundaryJets.Appendix.CommonHalfPlaneBeta
open scoped Topology BigOperators
set_option maxHeartbeats 1300000

theorem scalar_amplitude_normalization {N k : ℕ} (hN : 1 ≤ N)
    {B T P : ℝ} (hB : 0 < B) (hT : 0 < T) (hP : 0 < P) :
    let a : ℝ := ((N : ℝ)^2-1)/2
    let Q : ℝ := 2*(N : ℝ)*T/B
    (2*Real.pi) *
      ((2/(N.factorial : ℝ)) * (2^(N*(N-1)) : ℝ)⁻¹ *
        ((2*Real.pi)^N)⁻¹ * (B^(N^2))⁻¹) *
      Q^k *
      ((N.factorial : ℝ)*Real.pi^(((N : ℝ)-1)/2)*P/Real.sqrt (N : ℝ)) *
      (2*B^3)^a / Q^((k : ℝ)+1-a) =
    P*(N : ℝ)^(a-3/2)*T^(a-1)/Real.pi^(((N : ℝ)-1)/2) := by
  have hNR : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  dsimp only
  apply Real.log_injOn_pos (Set.mem_Ioi.mpr (by positivity))
    (Set.mem_Ioi.mpr (by positivity))
  simp (disch := positivity) only [Real.log_mul, Real.log_div,
    Real.log_inv, Real.log_pow, Real.log_rpow, Real.log_sqrt]
  push_cast
  rw [Nat.cast_sub hN, Nat.cast_one]
  ring



theorem mehta_factorial_product (n : ℕ) : partialMehtaProduct n=Negative.factorialProduct n := by
  unfold partialMehtaProduct Negative.factorialProduct
  exact Fin.prod_univ_eq_prod_range (fun i : ℕ => (i.factorial:ℝ)/(2:ℝ)^i) n

theorem radial_literal_gaussian (m : ℕ) (hm : 0<m) :
    LocalPeriod.literalGaussian m=Real.pi^((m:ℝ)/2)*((m+1).factorial:ℝ)*
      Negative.factorialProduct (m+1)/Real.sqrt ((m+1:ℕ):ℝ) := by
  have h:=Periods.manuscript_gaussian_period hm (m+1) le_rfl zero_lt_one (0:ℝ)
  change (∫ x : Fin m → ℝ,Real.exp (-(∑ i,(Periods.planeCoordinates m 0 x i)^2))*
    LocalPeriod.literalVandermonde m x)=_
  have hV (x : Fin m → ℝ) :
      retainedVandermonde (m+1) (m+1) le_rfl (Periods.planeCoordinates m 0 x)=LocalPeriod.literalVandermonde m x := by rfl
  simpa only [one_mul,neg_one_mul,zero_pow (by decide : 2≠0),mul_zero,zero_div,neg_zero,Real.exp_zero,Real.one_rpow,mul_one,
    hV,mehta_factorial_product] using h

theorem radial_center_amplitude {m : ℕ} {x q : ℝ} {σ : ISO.Sign} (ζ : ℂ)
    (hx : 0<x) (hx' : x<2) (hc : ISO.isCollision σ x (m+1) q) :
    densityA σ x q ζ (0 : ℂ × zeroSumDisplacements (m+1))=
      (ISO.centerWeight (m+1) (ISO.boundaryPhase x q):ℂ)*(I^((m+1)^2))⁻¹ := by
  have hh := (ISO.physical_center_phase hx hx' hc 0).2.2.2
  have h0 : chartPoint (n:=m+1) ζ 0=0 := by simp [chartPoint,radialDisplacement]
  unfold densityA
  rw [h0]
  simpa only [ofReal_zero,zero_mul,add_zero,ISO.commonCenterPhase_formula (Nat.succ_pos m),one_pow,mul_one,pow_two] using hh


theorem radial_center_mass {n : ℕ} (hn : 0<n) (ψ : ℝ) :
    ISO.centerWeight n ψ=(2*Real.pi)*
      ((2/(n.factorial:ℝ))*(2^(n*(n-1)):ℝ)⁻¹*((2*Real.pi)^n)⁻¹*((Real.sin ψ)^(n^2))⁻¹) := by
  have hp:=ISO.twice_pairCount_add n
  have hc : 2*ISO.pairCount n=n*(n-1) := by
    have h:=Nat.mul_sub_left_distrib n n 1
    simp only [Nat.mul_one] at h
    omega
  have hN : 2*ISO.pairCount n+n=n^2 := by simpa [pow_two] using hp
  have hvol : ((2*Real.pi)^(n-1))⁻¹=(2*Real.pi)*((2*Real.pi)^n)⁻¹ := by
    rw [show n=(n-1)+1 by omega,pow_succ]
    simp [mul_inv_rev,mul_assoc]
  have hpair : (((2:ℝ)⁻¹*(Real.sin ψ)⁻¹)^2)^ISO.pairCount n=
      ((2:ℝ)^(2*ISO.pairCount n))⁻¹*(Real.sin ψ^(2*ISO.pairCount n))⁻¹ := by
    rw [←pow_mul,mul_pow,inv_pow,inv_pow]
  unfold ISO.centerWeight
  rw [hpair,inv_pow,mul_inv_rev,hvol]
  rw [←hc,←hN,pow_add,mul_inv_rev]
  ring

/-- For Q>0 and R>0, a pure nonzero imaginary B lies off the log cut.
The beta power is unchanged by any compatible common shift of the logs.
This proof computes it using the specified principal value of B. -/
theorem radial_beta_branch {Q R : ℝ} (hQ : 0<Q) (hR : 0<R) {B : ℂ} (hB : B∈Complex.slitPlane)
    (a : ℝ) (k : ℕ) :
    betaBranchPower a (k+1) (Q:ℂ) (B/(R:ℂ))=
      ((R^a:ℝ):ℂ)/((((Q^((k:ℝ)+1-a):ℝ):ℂ))*B^(a:ℂ)) := by
  let H:=B/(R:ℂ)
  have hB0:=Complex.slitPlane_ne_zero hB
  have hR0 : (R:ℂ)≠0 := ofReal_ne_zero.mpr hR.ne'
  have hQ0 : (Q:ℂ)≠0 := ofReal_ne_zero.mpr hQ.ne'
  have hH : H≠0 := div_ne_zero hB0 hR0
  have hQR := mul_pos hQ hR
  have hlogH : Complex.log H= -(Real.log R:ℂ)+Complex.log B := by
    rw [show H=(R⁻¹:ℝ)*B by change B/(R:ℂ)=_;push_cast;ring,
      Complex.log_ofReal_mul (inv_pos.mpr hR) hB0,Real.log_inv,Complex.ofReal_neg]
  have hlogQ : Complex.log ((Q:ℂ)/H)=(Real.log Q:ℂ)+(Real.log R:ℂ)-Complex.log B := by
    rw [show (Q:ℂ)/H=((Q*R:ℝ):ℂ)*B⁻¹ by dsimp [H];push_cast;field_simp,
      Complex.log_ofReal_mul hQR (inv_ne_zero hB0),Real.log_mul hQ.ne' hR.ne',
      Complex.ofReal_add,Complex.log_inv _ (Complex.slitPlane_arg_ne_pi hB)]
    ring
  have hpow : H⁻¹^(k+1)=Complex.exp (-((k+1:ℕ):ℂ)*Complex.log H) := by
    rw [neg_mul,Complex.exp_neg,Complex.exp_nat_mul,Complex.exp_log hH,inv_pow]
  have hne : (((Q^((k:ℝ)+1-a):ℝ):ℂ))*B^(a:ℂ)≠0 :=
    mul_ne_zero (ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hQ _).ne') (Complex.cpow_ne_zero_iff.mpr (Or.inl hB0))
  apply (eq_div_iff hne).mpr
  change (H⁻¹^(k+1)*((Q:ℂ)/H)^((a:ℂ)-((k+1:ℕ):ℂ)))*_ = _
  rw [hpow,Complex.cpow_def_of_ne_zero (div_ne_zero hQ0 hH),Complex.ofReal_cpow hQ.le,
    Complex.ofReal_cpow hR.le,Complex.cpow_def_of_ne_zero hR0,Complex.cpow_def_of_ne_zero hQ0,Complex.cpow_def_of_ne_zero hB0,
    ←Complex.exp_add,←Complex.exp_add,←Complex.exp_add,hlogH,hlogQ,←Complex.ofReal_log hQ.le,←Complex.ofReal_log hR.le]
  congr 1
  push_cast
  ring

theorem radial_imaginary_common {d H : ℝ} (hd : 0<d) (hH : H≠0) :
    InCommonOpenHalfPlane ((d:ℂ)*1) (-I*(H:ℂ)) := by
  obtain hh|hh := lt_or_gt_of_ne hH
  · refine ⟨1-I,?_,?_⟩ <;> simp [Complex.mul_re,Complex.mul_im] <;> linarith
  · refine ⟨1+I,?_,?_⟩ <;> simp [Complex.mul_re,Complex.mul_im] <;> linarith

theorem radial_pole_scales {x q θ : ℝ} (ψ : ℝ) (n : ℕ)
    (ht : (Complex.exp ((θ:ℂ)*I))-(Complex.exp ((θ:ℂ)*I))⁻¹=2*I*(Real.sin θ:ℂ))
    (hψ : ISO.boundaryPhase x q=ψ) :
    (-I*(n:ℂ)/(Real.sin (ISO.boundaryPhase x q):ℂ))*
      ((Complex.exp ((θ:ℂ)*I))-(Complex.exp ((θ:ℂ)*I))⁻¹)=
      ((2*(n:ℝ)*Real.sin θ/Real.sin ψ:ℝ):ℂ) ∧
    I*(ISO.phaseCurvature x q:ℂ)/2=
      (-I*((x*(1-Real.cos q*Real.cos ψ):ℝ):ℂ))/((2*(Real.sin ψ)^3:ℝ):ℂ) := by
  rw [ht,hψ]
  constructor
  · simp only [ofReal_div,ofReal_mul,ofReal_ofNat,ofReal_natCast]
    linear_combination -(2*(n:ℂ)*(Real.sin θ:ℂ)/(Real.sin ψ:ℂ))*Complex.I_sq
  · simp only [ISO.phaseCurvature,hψ]
    push_cast
    ring

theorem exponential_phase_difference (θ : ℝ) :
    Complex.exp ((θ:ℂ)*I)-(Complex.exp ((θ:ℂ)*I))⁻¹=2*I*(Real.sin θ:ℂ) := by
  rw [←Complex.exp_neg,Complex.ofReal_sin,Complex.sin]
  ring_nf
  rw [Complex.I_sq]
  ring

end
end LinIsing.UISDC.Radial.Chart

/-! UISDC 1860–1907 and Appendix A.4. The unrotated chart integral on the
original independent Haar coordinates is the same cutoff period to which
the sharp theorem applies. At the center the selected d, h and the full
Gaussian produce the symmetric L formula, including its complex phase. -/
namespace LinIsing.UISDC.Radial.Chart
noncomputable section
open Set Filter Complex Metric MeasureTheory Asymptotics
open IsingBulk.AnisoF002.NegativeHT IsingBulk.AnisoF002.NegativeHT.Angular
open IsingBulk.AnisoF002.Isotropic IsingBulk.AnisoF002.RegularTail
open BoundaryJets.Appendix BoundaryJets.Appendix.CommonHalfPlaneBeta
open IsingManuscript.UISDC
open scoped Topology BigOperators
set_option maxHeartbeats 1500000

def radialChartCutoff (m : ℕ) (R : ℝ) (v : constrainedPlane m) : ℂ :=
  (ISO.collisionCutoff 0 R ((independentChart m).symm v):ℝ)

theorem radial_cutoff_properties (m : ℕ) {R : ℝ} (hR : 0<R) :
    Measurable (radialChartCutoff m R) ∧ (∀ v,‖radialChartCutoff m R v‖≤1) ∧
      (∀ᶠ v in 𝓝 (0:constrainedPlane m),radialChartCutoff m R v=1) ∧
      ∀ v∉closedBall (0:constrainedPlane m) R,radialChartCutoff m R v=0 := by
  have hcoord (v : constrainedPlane m) :
      ISO.chartRadius 0 ((independentChart m).symm v)=‖v‖ := by
    rw [ISO.chartRadius_zero]
    change ‖independentChart m ((independentChart m).symm v)‖=‖v‖
    rw [LinearEquiv.apply_symm_apply]
  refine ⟨Complex.continuous_ofReal.measurable.comp
    ((ISO.collisionCutoff_smooth (d:=1) 0 R).continuous.measurable.comp
      (independentChart m).toContinuousLinearEquiv.symm.continuous.measurable),?_,?_,?_⟩
  · intro v
    rw [radialChartCutoff,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (ISO.collisionCutoff_range _ _ _).1]
    exact (ISO.collisionCutoff_range _ _ _).2
  · filter_upwards [ball_mem_nhds (0:constrainedPlane m) (half_pos hR)] with v hv
    have hh : ‖v‖≤R/2 := (show ‖v‖<R/2 by simpa [mem_ball] using hv).le
    simp [radialChartCutoff,ISO.collisionCutoff_inside hR ((hcoord v).symm ▸ hh)]
  · intro v hv
    have hh : R≤‖v‖ := le_of_lt (lt_of_not_ge (by simpa [mem_closedBall] using hv))
    simp [radialChartCutoff,ISO.collisionCutoff_outside hR ((hcoord v).symm ▸ hh)]

theorem two_chart_vandermondes (m : ℕ) (x : Fin m → ℝ) :
    (ISO.planeVandermonde (ISO.realTangentMap x):ℂ)=(LocalPeriod.literalVandermonde m x:ℂ) := by
  let v:=ISO.independentAngles x
  have he : (fun i => Periods.planeCoordinates m 0 x i)=v := by
    funext i
    dsimp only [v]
    rw [ISO.independentAngles_raw]
    simp [Periods.planeCoordinates]
  unfold LocalPeriod.literalVandermonde
  rw [←ISO.physical_vandermonde_on_plane]
  simp only [Complex.ofReal_prod,Complex.ofReal_pow,Complex.ofReal_sub]
  change ManuscriptCauchy.unordered (fun i j => ((v i:ℂ)-(v j:ℂ))^2)=_
  rw [←InteriorSite.pair_order,Negative.original_pair_order]
  apply Finset.prod_congr rfl
  intro e _
  simp only [←congrFun he]

theorem literal_real_chart (m : ℕ) (σ : ISO.Sign) (x q : ℝ) (ζ z : ℂ) {R : ℝ} (hR : 0<R) :
    ISO.localChartIntegral m σ x q 1 R (radialDisplacement ζ z)=
      LocalPeriod.literalPeriod m (densityA σ x q ζ) (denominatorD σ x q ζ) (radialChartCutoff m R) z := by
  let F := ISO.weightedChartKernel (m:=m) σ x q 1 R (radialDisplacement ζ z)
  have hs (y : Fin m → ℝ) (hy : y∉ISO.chartWindow m R) : F y=0 := by
    have hr : R≤ISO.chartRadius 0 y := by rw [ISO.chartRadius_zero];exact (lt_of_not_ge (fun h => hy (ISO.chartWindow_mem.mpr h))).le
    simp [F,ISO.weightedChartKernel,ISO.collisionCutoff_outside hR hr]
  rw [ISO.localChartIntegral,setIntegral_eq_integral_of_forall_compl_eq_zero hs]
  apply integral_congr_ae
  refine Eventually.of_forall fun y => ?_
  simp only [F,ISO.weightedChartKernel,radialChartCutoff,
    LinearEquiv.symm_apply_apply, two_chart_vandermondes,densityA,denominatorD,chartPoint]
  change _=(ISO.collisionCutoff 0 R y:ℂ)*((LocalPeriod.literalVandermonde m y:ℂ)*
    ISO.chartB σ x q 1 (radialDisplacement ζ z,ISO.complexTangent (ISO.independentAngles y))/
    ISO.chartD σ x q 1 (radialDisplacement ζ z,ISO.complexTangent (ISO.independentAngles y)))
  ring

theorem original_real_chart (m : ℕ) {σ : ISO.Sign} {x q : ℝ} (ζ : ℂ)
    (hx : 0<x) (hx' : x<2) (hc : ISO.isCollision σ x (m+1) q) :
    ∀ᶠ R in 𝓝[>] (0:ℝ),∀ᶠ z in 𝓝 (0:ℂ),
      ISO.regularGraphIntegral σ x 0 (ISO.angularCube m) (ISO.collisionCutoff q R)
        ((x:ℂ)+radialDisplacement ζ z)=
      LocalPeriod.literalPeriod m (densityA σ x q ζ) (denominatorD σ x q ζ) (radialChartCutoff m R) z := by
  filter_upwards [ISO.finite_chart_piece_identity hx hx' hc 0,self_mem_nhdsWithin] with R hR hRpos
  obtain ⟨ρ,hρ,h⟩:=hR
  have ht : Tendsto (radialDisplacement ζ) (𝓝 0) (𝓝 0) := by
    simpa [radialDisplacement] using (radial_energy_analytic ζ).continuousAt.tendsto
  filter_upwards [ht (ball_mem_nhds _ hρ)] with z hz
  simpa only [Complex.ofReal_zero,zero_mul,add_zero] using (h _ hz).trans
    (by simpa only [Complex.ofReal_zero,zero_mul,add_zero] using literal_real_chart m σ x q ζ z hRpos)

theorem radial_shape_order {m : ℕ} (hm : 0<m) :
    radialShape m=Negative.alpha (m+1) ∧ collisionOrder m=radialDerivativeOrder (m+1) := by
  have hshape:=LocalPeriod.source_shape hm
  refine ⟨hshape,?_⟩
  rw [collisionOrder,hshape]
  let n:=m+1
  have hN : 1≤n^2 := Nat.succ_le_of_lt (pow_pos (Nat.succ_pos m) 2)
  have lo : 2*radialDerivativeOrder n≤n^2-1 := by unfold radialDerivativeOrder;omega
  have hi : n^2-1<2*(radialDerivativeOrder n+1) := by unfold radialDerivativeOrder;omega
  have hlo : (2:ℝ)*(radialDerivativeOrder n:ℝ)≤((n^2-1:ℕ):ℝ) := by exact_mod_cast lo
  have hhi : ((n^2-1:ℕ):ℝ)<2*((radialDerivativeOrder n:ℝ)+1) := by exact_mod_cast hi
  rw [Nat.cast_sub hN,Nat.cast_pow,Nat.cast_one] at hlo hhi
  have hpos : 0≤((n:ℝ)^2-1)/2 := by linarith [show 0≤(radialDerivativeOrder n:ℝ) by positivity]
  apply (Nat.floor_eq_iff hpos).mpr
  constructor <;> linarith

def energyChartAmplitude (n : ℕ) (θ curvature : ℝ) : ℂ :=
  let a:=Negative.alpha n
  let k:=radialDerivativeOrder n
  (I^(n^2))⁻¹*(-1:ℂ)^k*(Real.Gamma ((k:ℝ)+1-a):ℂ)*(Negative.factorialProduct n:ℂ)*
    (((n:ℝ)^(a-3/2):ℝ):ℂ)*((Real.sin θ^(a-1):ℝ):ℂ)/
      (((Real.pi^(((n:ℝ)-1)/2):ℝ):ℂ)*(-I*(curvature:ℂ))^(a:ℂ))

theorem energy_amplitude_phase (D : PrimeFamily) :
    (zeta D^radialDerivativeOrder (particle D))⁻¹*energyChartAmplitude (particle D) (theta D) (H D)=
      firstChartAmplitude D := by
  have he : (zeta D^radialDerivativeOrder (particle D))⁻¹=
      exp (-(radialDerivativeOrder (particle D):ℂ)*(theta D:ℂ)*I) := by
    rw [zeta,←Complex.exp_nat_mul,←Complex.exp_neg]
    congr 1
    ring
  rw [he,firstChartAmplitude,energyChartAmplitude]
  ring

theorem original_compatible_leading {m : ℕ} (hm : 0<m) (k : ℕ) {θ ψ X : ℝ}
    (hθ : 0<Real.sin θ) (hψ : 0<Real.sin ψ) (hX : X≠0) :
    let n:=m+1
    let a:=Negative.alpha n
    let d:=2*(n:ℝ)*Real.sin θ/Real.sin ψ
    let R : ℝ:=2*(Real.sin ψ)^3
    let ν:=(k:ℝ)+1-a
    collisionLeadingGamma m k ν ((ISO.centerWeight n ψ:ℂ)*(I^(n^2))⁻¹)
      (d:ℂ) ((-I*(X:ℂ))/(R:ℂ)) 1 =
    (I^(n^2))⁻¹*(-1:ℂ)^k*(Real.Gamma ν:ℂ)*(Negative.factorialProduct n:ℂ)*
      (((n:ℝ)^(a-3/2):ℝ):ℂ)*((Real.sin θ^(a-1):ℝ):ℂ)/
      (((Real.pi^(((n:ℝ)-1)/2):ℝ):ℂ)*(-I*(X:ℂ))^(a:ℂ)) := by
  intro n a d R ν
  have hnr : (0:ℝ)<n := by dsimp [n];positivity
  have hd : 0<d := by dsimp [d];positivity
  have hR : 0<R := by dsimp [R];positivity
  have hslit : -I*(X:ℂ)∈slitPlane := Or.inr (by simpa [Complex.mul_im] using neg_ne_zero.mpr hX)
  have hP : 0<Negative.factorialProduct n := by
    unfold Negative.factorialProduct
    exact Finset.prod_pos (fun _ _ => by positivity)
  have hpi : (m:ℝ)/2=((n:ℝ)-1)/2 := by dsimp [n];push_cast;ring
  have hreal : ISO.centerWeight n ψ*d^k*LocalPeriod.literalGaussian m*R^a/d^ν =
      Negative.factorialProduct n*(n:ℝ)^(a-3/2)*Real.sin θ^(a-1)/Real.pi^(((n:ℝ)-1)/2) := by
    rw [radial_center_mass (Nat.succ_pos m),radial_literal_gaussian m hm,hpi]
    rw [mul_comm (Real.pi^(((n:ℝ)-1)/2)) ((m+1).factorial:ℝ)]
    exact scalar_amplitude_normalization (N:=n) (k:=k) (Nat.succ_pos m) hψ hθ hP
  rw [collisionLeadingGamma,mul_one,(radial_shape_order hm).1,radial_beta_branch hd hR hslit,
    LocalPeriod.literal_gaussian_value]
  have hh:=congrArg Complex.ofReal hreal
  push_cast at hh
  have hden : ((Real.pi^(((n:ℝ)-1)/2):ℝ):ℂ)≠0 := ofReal_ne_zero.mpr (Real.rpow_pos_of_pos Real.pi_pos _).ne'
  calc
    _ = ((I^(n^2))⁻¹*(-1:ℂ)^k*(Real.Gamma ν:ℂ)/(-I*(X:ℂ))^(a:ℂ))*
      ((ISO.centerWeight n ψ:ℂ)*(d:ℂ)^k*(LocalPeriod.literalGaussian m:ℂ)*((R^a:ℝ):ℂ)/((d^ν:ℝ):ℂ)) := by simp only [div_eq_mul_inv,mul_inv_rev];ring
    _ = _ := by rw [hh];simp only [div_eq_mul_inv,mul_inv_rev];ring

theorem radial_point_top {m : ℕ} (hm : 0<m) {x q θ : ℝ} {σ : ISO.Sign}
    (hx : 0<x) (hx' : x<2) (hc : ISO.isCollision σ x (m+1) q) (hθ : 0<Real.sin θ) :
    let n:=m+1
    let ψ:=ISO.boundaryPhase x q
    let X:=x*(1-Real.cos q*Real.cos ψ)
    let k:=radialDerivativeOrder n
    let ν:=(k:ℝ)+1-Negative.alpha n
    let ζ:=exp ((θ:ℂ)*I)
    ∀ᶠ R in 𝓝[>] (0:ℝ),
      let f:=fun z : ℂ => ISO.localChartIntegral m σ x q 1 R (radialDisplacement ζ z)
      ((fun e : ℝ => iteratedDeriv k f (e:ℂ)-energyChartAmplitude n θ X/(e^ν:ℝ))
        =O[𝓝[>] 0] (fun e => if ν=1 then 1+|Real.log e| else (1:ℝ))) ∧
      ∀ j<k,(fun e : ℝ => iteratedDeriv j f (e:ℂ))=O[𝓝[>] 0]
        (fun e => if ν=1 ∧ j+1=k then 1+|Real.log e| else (1:ℝ)) := by
  intro n ψ X k ν ζ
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
  let A:=densityA (n:=n) σ x q ζ
  let D:=denominatorD (n:=n) σ x q ζ
  have hA:=local_analytic ζ hx hx' hc
  have hscale:=radial_pole_scales (x:=x) (q:=q) ψ n (exponential_phase_difference θ) rfl
  have hD : (fun p => D p-(d:ℂ)*p.1-h*planeCollisionQuadratic m p.2)=O[𝓝 0] collisionRemainderWeight := by
    have h₁ : (-I*(n:ℂ)/(Real.sin (ISO.boundaryPhase x q):ℂ))*(ζ-ζ⁻¹)=(d:ℂ) := hscale.1
    have h₂ : I*(ISO.phaseCurvature x q:ℂ)/2=h := hscale.2
    have ht:=complex_radial_denominator ζ hx hx' hc
    change (fun p => D p-((-I*(n:ℂ)/(Real.sin (ISO.boundaryPhase x q):ℂ))*(ζ-ζ⁻¹))*p.1-
      (I*(ISO.phaseCurvature x q:ℂ)/2)*planeCollisionQuadratic m p.2)=O[𝓝 0] collisionRemainderWeight at ht
    rw [h₁,h₂] at ht
    exact ht
  obtain ⟨R₀,hR₀,hperiod⟩:=local_period (tau:=1) hm hA.1 hA.2 (ofReal_ne_zero.mpr hd.ne') hh₀ hD hplane
  have hshape:=radial_shape_order hm
  have hν : collisionNu m=ν := by simp only [collisionNu,hshape];rfl
  have hlead : collisionLeadingGamma m k ν (A (0,0)) (d:ℂ) h 1=energyChartAmplitude n θ X := by
    rw [show A (0,0)=(ISO.centerWeight n ψ:ℂ)*(I^(n^2))⁻¹ from radial_center_amplitude ζ hx hx' hc]
    exact original_compatible_leading hm k hθ hψ hX.ne'
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ)),mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hR₀)] with R hR hsmall
  have hR' : 0<R:=hR
  obtain ⟨hχ,hχb,hχ1,hχs⟩:=radial_cutoff_properties m hR'
  obtain ⟨res⟩:=hperiod (radialChartCutoff m R) hχ ⟨1,hχb⟩ hχ1
    (fun v hv => hχs v (fun hmem => hv (closedBall_subset_closedBall hsmall.le hmem)))
  have heq : collisionCutoffIntegral m A D (radialChartCutoff m R)=
      (fun z : ℂ => ISO.localChartIntegral m σ x q 1 R (radialDisplacement ζ z)) := by
    rw [LocalPeriod.literal_period_value]
    exact funext (fun z => (literal_real_chart m σ x q ζ z hR').symm)
  constructor
  · have htop:=res.top_sharp
    rw [heq,hν,hshape.2,hlead] at htop
    simpa only [one_mul] using htop
  · intro j hj
    have hlow:=res.lower_bound j (by simpa only [hshape.2] using hj)
    have heq' := heq
    dsimp only [A,D] at heq'
    simpa only [heq',hν,hshape.2,one_mul] using hlow

end
end LinIsing.UISDC.Radial.Chart

