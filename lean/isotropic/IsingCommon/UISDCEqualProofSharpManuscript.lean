import IsingCommon.UISDCEqualProofSymmetricRemainder
import IsingCommon.UISDCEqualProofUnrotated
import IsingCommon.UISDCEqualProofPrimeArithmetic
import IsingCommon.ISOJetProductChain
import IsingCommon.UISDCEqualProofBudgetManuscript
import IsingCommon.UISDCEqualProofParity
import IsingCommon.ISOTailOnRay
import Mathlib.Analysis.Complex.RealDeriv
import IsingCommon.UISDCEqualProofSharpTaylor
import IsingCommon.ISOTemperatureUnits
import IsingCommon.ISOObservableJets

/-! UISDC 1880–1898. Supply the printed mixed remainder to the common-half-plane period theorem on the actual measured chart. -/
namespace LinIsing.UISDC.Radial.Chart
noncomputable section
open Set Filter Complex Metric MeasureTheory Asymptotics
open IsingBulk.AnisoF002.NegativeHT IsingBulk.AnisoF002.NegativeHT.Angular
open IsingBulk.AnisoF002.Isotropic IsingBulk.AnisoF002.RegularTail
open BoundaryJets.Appendix BoundaryJets.Appendix.CommonHalfPlaneBeta
open IsingManuscript.UISDC
open scoped Topology BigOperators
set_option maxHeartbeats 1500000

theorem source_weight_to_appendix (m : ℕ) :
    (fun p : ℂ × zeroSumDisplacements (m+1) =>
      ‖p.1‖^2+‖p.1‖*‖planeCollisionQuadratic m p.2‖+‖p.2‖^3)=O[𝓝 0] collisionRemainderWeight := by
  let N:ℝ:=m+1
  apply IsBigO.of_bound N
  have hnear : ∀ᶠ p : ℂ × zeroSumDisplacements (m+1) in 𝓝 0,‖p.2‖<1 :=
    (continuous_norm.comp continuous_snd).continuousAt.eventually_lt continuousAt_const (by simp)
  filter_upwards [hnear] with p hp
  have hq:=planeCollisionQuadratic_norm_le m p.2
  have hn : 1≤N:=by dsimp [N];linarith only [Nat.cast_nonneg (α:=ℝ) m]
  have hq' : ‖planeCollisionQuadratic m p.2‖≤N*‖p.2‖ := by
    convert hq.trans (mul_le_mul_of_nonneg_left (show ‖p.2‖^2≤‖p.2‖ by
      nlinarith only [mul_nonneg (norm_nonneg p.2) (sub_nonneg.mpr hp.le)]) (by positivity)) using 1
    push_cast
    rfl
  change ‖‖p.1‖^2+‖p.1‖*‖planeCollisionQuadratic m p.2‖+‖p.2‖^3‖≤N*‖‖p.1‖^2+‖p.1‖*‖p.2‖+‖p.2‖^3‖
  rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_left hq' (norm_nonneg p.1),
    mul_nonneg (sub_nonneg.mpr hn) (sq_nonneg ‖p.1‖),
    mul_nonneg (sub_nonneg.mpr hn) (pow_nonneg (norm_nonneg p.2) 3)]

theorem original_radial_point_top {m : ℕ} (hm : 0<m) {x q θ : ℝ} {σ : ISO.Sign}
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
    have ht:=(manuscript_radial_remainder ζ hx hx' hc).trans (source_weight_to_appendix m)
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

/-! UISDC 1854–1910, 2040–2050. Take derivatives of the original
finite coefficient on the open radial side. The constant is the sum of
the *complex* local constants before taking any norm; the same formula
also applies to the two-point primitive diagonal. -/
namespace LinIsing.UISDC.Radial.Chart
noncomputable section
open Set Filter Complex Metric Asymptotics ISO
open IsingManuscript.UISDC
open scoped Topology BigOperators
set_option maxHeartbeats 1200000

theorem positive_radius_upper {θ : ℝ} (hθ : 0<Real.sin θ) :
    let ζ:=exp ((θ:ℂ)*I)
    Tendsto (fun t : ℝ => radialDisplacement ζ (t:ℂ)) (𝓝[>] 0) (𝓝[openUpper] 0) := by
  intro ζ
  have hi : ζ.im=Real.sin θ:=Complex.exp_ofReal_mul_I_im θ
  have hi' : (ζ⁻¹).im= -Real.sin θ := by
    rw [Complex.inv_im,Complex.normSq_eq_norm_sq,show ‖ζ‖=1 from norm_exp_ofReal_mul_I _,one_pow,div_one,hi]
  apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
  · have hz : ContinuousAt (radialDisplacement ζ) ((0:ℝ):ℂ):=by simpa using (radial_energy_analytic ζ).continuousAt
    have h:=hz.tendsto.comp (continuous_ofReal.continuousAt (x:=(0:ℝ))).tendsto
    simpa only [Function.comp_def,ofReal_zero,radialDisplacement,mul_zero,zero_div,sub_zero] using h.mono_left
      (show 𝓝[>] (0:ℝ)≤𝓝 0 from nhdsWithin_le_nhds)
  · filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with t ht
    have ht' : 0<t:=ht
    have he : radialDisplacement ζ (t:ℂ)=ζ*(t:ℂ)-ζ⁻¹*((t/(1+t):ℝ):ℂ) := by
      unfold radialDisplacement
      push_cast
      ring
    change 0<(radialDisplacement ζ (t:ℂ)).im
    rw [he]
    simp only [Complex.sub_im,Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,mul_zero,zero_add,hi,hi']
    rw [neg_mul,sub_neg_eq_add]
    exact add_pos (mul_pos hθ ht') (mul_pos hθ (div_pos ht' (by linarith)))

theorem regular_radial_bound {f : ℂ→ℂ} (hf : AnalyticAt ℂ f 0) (k : ℕ) :
    (fun t : ℝ => iteratedDeriv k f (t:ℂ))=O[𝓝[>] 0] (fun _ => (1:ℝ)) := by
  have ha : AnalyticAt ℂ (iteratedDeriv k f) 0 := by
    induction k with
    | zero => simpa only [iteratedDeriv_zero] using hf
    | succ k ih => rw [iteratedDeriv_succ];exact ih.deriv
  have ht : Tendsto (fun t : ℝ => (t:ℂ)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [ofReal_zero] using continuous_ofReal.continuousAt.tendsto.mono_left
      (show 𝓝[>] (0:ℝ)≤𝓝 0 from nhdsWithin_le_nhds)
  exact (ha.continuousAt.tendsto.comp ht).isBigO_one ℝ

theorem one_le_logweight (p : Prop) [Decidable p] :
    (fun _ : ℝ => (1:ℝ))=O[𝓝[>] 0] (fun t => if p then 1+|Real.log t| else 1) := by
  apply IsBigO.of_bound 1
  apply Eventually.of_forall
  intro t
  by_cases h : p
  · simp only [ite_eq_left h,Real.norm_of_nonneg (by positivity : 0≤1+|Real.log t|),one_mul,norm_one]
    linarith [abs_nonneg (Real.log t)]
  · simp [h]

theorem actual_particle_center_sum {m : ℕ} (hm : 0<m) (σ : Sign) {x θ : ℝ} (hx : 0<x)
    (hx' : x<2) (hθ : 0<Real.sin θ)
    (hno : ∀ t,onGrid σ (m+1) t → x≠1+Real.cos t) :
    let n:=m+1
    let k:=radialDerivativeOrder n
    let ν:=(k:ℝ)+1-Negative.alpha n
    let ζ:=exp ((θ:ℂ)*I)
    let S:=collisionCenters σ x m
    let L:=fun q => energyChartAmplitude n θ (x*(1-Real.cos q*Real.cos (boundaryPhase x q)))
    let F:=fun z : ℂ => particleCoefficient σ n ((x:ℂ)+radialDisplacement ζ z)
    ((fun t : ℝ => iteratedDeriv k F (t:ℂ)-(∑ q∈S,L q)/(t^ν:ℝ))=O[𝓝[>] 0]
       (fun t => if ν=1 then 1+|Real.log t| else (1:ℝ))) ∧
    ∀ j<k,(fun t : ℝ => iteratedDeriv j F (t:ℂ))=O[𝓝[>] 0]
      (fun t => if ν=1 ∧ j+1=k then 1+|Real.log t| else (1:ℝ)) := by
  intro n k ν ζ S L F
  have hq (q : ℝ) (hq : q∈S) := original_radial_point_top hm hx hx' (collisionCenters_mem.mp hq) hθ
  obtain ⟨R,⟨G,hG,hE,hCA⟩,hper⟩:=
    ((finite_unrotated_periods hm σ hx hx' hno).and ((Filter.eventually_all_finset S).mpr hq)).exists
  let T:=radialDisplacement ζ
  let H:=fun z => G ((x:ℂ)+T z)
  let C:=fun q z => localChartIntegral m σ x q 1 R (T z)
  have hT : AnalyticAt ℂ T 0:=radial_energy_analytic ζ
  have hT0 : T 0=0:=by simp [T,radialDisplacement]
  have hH : AnalyticAt ℂ H 0:=hG.comp_of_eq (analyticAt_const.add hT) (by rw [hT0,add_zero])
  have hcast : Tendsto (fun t : ℝ => (t:ℂ)) (𝓝[>] 0) (𝓝 0):=by
    simpa only [ofReal_zero] using continuous_ofReal.continuousAt.tendsto.mono_left
      (show 𝓝[>] (0:ℝ)≤𝓝 0 from nhdsWithin_le_nhds)
  have hpos:=positive_radius_upper hθ
  have hjet : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ),∀ j,iteratedDeriv j F (t:ℂ)=
      iteratedDeriv j H (t:ℂ)+∑ q∈S,iteratedDeriv j (C q) (t:ℂ) := by
    filter_upwards [hpos.eventually hE,hpos.eventually hCA,hcast.eventually hT.eventually_analyticAt,
      hcast.eventually hH.eventually_analyticAt] with t he ha hTt hHt
    have hC (q) (hq : q∈S) : AnalyticAt ℂ (C q) (t:ℂ):=(ha q hq).comp hTt
    have he' : F=ᶠ[𝓝 (t:ℂ)] (fun z => H z+∑ q∈S,C q z):=he.comp_tendsto hTt.continuousAt.tendsto
    intro j
    rw [he'.iteratedDeriv_eq j,iteratedDeriv_fun_add hHt.contDiffAt
      (Finset.analyticAt_fun_sum _ hC).contDiffAt,iteratedDeriv_fun_sum (fun q hq => (hC q hq).contDiffAt)]
  constructor
  · have hp (q : ℝ) (hq : q∈S) :
        (fun t : ℝ => iteratedDeriv k (C q) (t:ℂ)-L q/(t^ν:ℝ))=O[𝓝[>] 0]
          (fun t => if ν=1 then 1+|Real.log t| else (1:ℝ)) := (hper q hq).1
    have hsum:=IsBigO.sum (s:=S) hp
    have he:=((regular_radial_bound hH k).trans (one_le_logweight (ν=1))).add hsum
    apply he.congr' _ EventuallyEq.rfl
    filter_upwards [hjet] with t ht
    rw [ht k]
    simp only [Finset.sum_apply,Finset.sum_sub_distrib,Finset.sum_div]
    ring
  · intro j hj
    have hp (q : ℝ) (hq : q∈S) :
        (fun t : ℝ => iteratedDeriv j (C q) (t:ℂ))=O[𝓝[>] 0]
          (fun t => if ν=1 ∧ j+1=k then 1+|Real.log t| else (1:ℝ)) := (hper q hq).2 j hj
    have hsum:=IsBigO.sum (s:=S) hp
    have he:=((regular_radial_bound hH j).trans (one_le_logweight (ν=1 ∧ j+1=k))).add hsum
    apply he.congr' _ EventuallyEq.rfl
    exact hjet.mono (fun t ht => by simpa only [Pi.add_apply,Finset.sum_apply] using (ht j).symm)

theorem positive_four_constants {D : PrimeFamily} (hD : Admissible D) (hx : 0<E D) {m : ℕ}
    (hm : particle D=m+1) :
    (∑ q∈collisionCenters .plus (E D) m,energyChartAmplitude (particle D) (theta D)
        (E D*(1-Real.cos q*Real.cos (boundaryPhase (E D) q))))=
      4*energyChartAmplitude (particle D) (theta D) (H D) := by
  classical
  let a:=angle D.p D.a
  let b:=angle D.p D.b
  let S:=({a,-a,b,-b}:Finset ℝ)
  have hset : collisionCenters .plus (E D) m=S := by
    ext q
    rw [collisionCenters_mem,←hm,Arithmetic.positive_first_resonances hD hx q]
    simp [S,a,b]
  have hc : S.card=4:=Arithmetic.four_distinct_angles hD
  have hE : E D=Real.cos a+Real.cos b:=rfl
  have hlow:=(selected_energy_and_curvature hD).2.1
  have hu (q : ℝ) (hq : q∈S) : E D*(1-Real.cos q*Real.cos (boundaryPhase (E D) q))=H D := by
    have hr : isCollision .plus (E D) (m+1) q:=collisionCenters_mem.mp (by rw [hset];exact hq)
    have hcos:=(interior_phase hx hlow hr.1).2.2
    change E D*(1-Real.cos q*Real.cos (boundaryPhase (E D) q))=E D*(1-Real.cos a*Real.cos b)
    rw [hcos,hE]
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at hq
    rcases hq with rfl|rfl|rfl|rfl
    all_goals try rw [Real.cos_neg]
    all_goals ring
  rw [hset,Finset.sum_congr rfl (fun q hq => congrArg _ (hu q hq)),Finset.sum_const,hc,nsmul_eq_mul]
  norm_num

end
end LinIsing.UISDC.Radial.Chart

/-! UISDC 1838–1855, 1889–1909. On the negative odd family the positive
energy representative uses the shifted grid in BOTH angles. Translating
the grid is performed before comparing the four complex constants. -/
namespace LinIsing.UISDC.Radial.Chart
noncomputable section
open Set Filter Complex Metric Asymptotics ISO EqualRatio Arithmetic
open IsingManuscript.UISDC
open scoped Topology BigOperators ComplexConjugate
set_option maxHeartbeats 1100000

theorem reflected_unit_angle (q : ℝ) : unitAngle (Real.pi-q)= -(unitAngle q)⁻¹ := by
  simp only [unitAngle,ofReal_sub,sub_mul,Complex.exp_sub,Complex.exp_pi_mul_I,div_eq_mul_inv,neg_one_mul]

theorem odd_shifted_grid {n : ℕ} (ho : Odd n) (q : ℝ) :
    onGrid .minus n q ↔ onGrid .plus n (Real.pi-q) := by
  change unitAngle q^n= -1 ↔ unitAngle (Real.pi-q)^n=1
  rw [reflected_unit_angle,ho.neg_pow,inv_pow]
  constructor
  · intro h;rw [h];norm_num
  · intro h
    have he : (unitAngle q^n)⁻¹= -1:=by linear_combination -h
    simpa using congrArg Inv.inv he

theorem reflected_admissible_angle {D : PrimeFamily} (hD : Admissible D) (hx : E D<0) :
    D.high=true ∧ Odd (particle D) := by
  have he:=selected_energy_and_curvature hD
  by_cases hh : D.high=true
  · exact ⟨hh,by rw [particle,ite_eq_left hh];exact hD.1.odd_of_ne_two (by have := hD.2.1;omega)⟩
  · have hfalse : D.high=false:=by cases h:D.high <;> simp_all
    have hp:=he.2.2.2.2 hfalse
    have hsin:=angle_between hD.2.2.1 hD.2.2.2.1
    have hbounds := strict_cos_bounds hsin.1 hsin.2
    have hmul : Real.cos (angle D.p D.a)*Real.cos (angle D.p D.b)<1 :=
      calc
        _ ≤ |Real.cos (angle D.p D.a)*Real.cos (angle D.p D.b)| := le_abs_self _
        _ ≤ |Real.cos (angle D.p D.a)| * 1 := by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨Real.neg_one_le_cos _,Real.cos_le_one _⟩) (abs_nonneg _)
        _ < 1 := by rw [mul_one];exact abs_lt.mpr hbounds
    exact (not_lt_of_ge hp.le (mul_neg_of_neg_of_pos hx (sub_pos.mpr hmul))).elim

theorem symmetric_collisions {σ : Sign} {n : ℕ} {x u v : ℝ}
    (hx : 0<x) (hu : u∈Ioo 0 Real.pi) (hv : v∈Ioo 0 Real.pi) (h : x=Real.cos u+Real.cos v)
    (gu : onGrid σ n u) (gv : onGrid σ n v) :
    isCollision σ x n u ∧ isCollision σ x n (-u) := by
  have hu' := strict_cos_bounds hu.1 hu.2
  have hv' := strict_cos_bounds hv.1 hv.2
  have hwin : u<endpointAngle x := by
    have H:=Real.arccos_lt_arccos (x:=x-1) (y:=Real.cos u) (by linarith) (by linarith) hu'.2.le
    rw [Real.arccos_cos hu.1.le hu.2.le] at H
    exact H
  have hphase : boundaryPhase x u=v := by
    rw [boundaryPhase,show x-Real.cos u=Real.cos v by linarith,Real.arccos_cos hv.1.le hv.2.le]
  have hp' : boundaryPhase x (-u)=v:=by simpa [boundaryPhase] using hphase
  have gneg : onGrid σ n (-u) := by
    unfold onGrid at gu ⊢
    rw [ofReal_neg,neg_mul,Complex.exp_neg,inv_pow,gu]
    cases σ <;> norm_num [signValue]
  exact ⟨⟨by simpa [abs_of_pos hu.1] using hwin,gu,hphase.symm ▸ gv⟩,
    ⟨by simpa [abs_of_pos hu.1] using hwin,gneg,hp'.symm ▸ gv⟩⟩

theorem reflected_first_centers {D : PrimeFamily} (hD : Admissible D) (hx : E D<0) (q : ℝ) :
    let a:=Real.pi-angle D.p D.a
    let b:=Real.pi-angle D.p D.b
    isCollision .minus (-E D) (particle D) q ↔ q=a ∨ q= -a ∨ q=b ∨ q= -b := by
  intro a b
  have ho:=(reflected_admissible_angle hD hx).2
  have ha:=angle_between hD.2.2.1 hD.2.2.2.1
  have hb:=angle_between hD.2.2.2.2.1 hD.2.2.2.2.2.1
  have ha' : a∈Ioo 0 Real.pi:=⟨sub_pos.mpr ha.2,sub_lt_self _ ha.1⟩
  have hb' : b∈Ioo 0 Real.pi:=⟨sub_pos.mpr hb.2,sub_lt_self _ hb.1⟩
  have he : -E D=Real.cos a+Real.cos b:=by simp [a,b,E,Real.cos_pi_sub];ring
  have ga : onGrid .minus (particle D) a:=(odd_shifted_grid ho a).mpr
    (by simpa [a] using prime_grid_order (a:=D.a) D hD.1)
  have gb : onGrid .minus (particle D) b:=(odd_shifted_grid ho b).mpr
    (by simpa [b] using prime_grid_order (a:=D.b) D hD.1)
  constructor
  · intro hc
    let φ:=boundaryPhase (-E D) q
    have hlow:=(selected_energy_and_curvature hD).1
    have hf : Real.cos φ= -E D-Real.cos q:=
      (interior_phase (neg_pos.mpr hx) (by linarith) hc.1).2.2
    have hq:=(odd_shifted_grid ho q).mp hc.2.1
    have hφ:=(odd_shifted_grid ho φ).mp hc.2.2
    have hrel : E D=Real.cos (Real.pi-q)+Real.cos (Real.pi-φ):=by rw [Real.cos_pi_sub,Real.cos_pi_sub,hf];ring
    have H:=first_grid_pair hD hq hφ hrel
    have inj {w : ℝ} (hw : w∈Ioo 0 Real.pi) (h : Real.cos q=Real.cos w) : q=w ∨ q= -w := by
      have hi := Real.injOn_cos ⟨abs_nonneg q,(hc.1.trans_le (Real.arccos_le_pi _)).le⟩
        ⟨hw.1.le,hw.2.le⟩ ((Real.cos_abs _).trans h)
      exact (abs_eq hw.1.le).mp hi
    rcases H with h|h
    · have eq : Real.cos q=Real.cos a:=by simpa [a,Real.cos_pi_sub] using congrArg Neg.neg h.1
      exact (inj ha' eq).elim Or.inl (fun hh => Or.inr (Or.inl hh))
    · have eq : Real.cos q=Real.cos b:=by simpa [b,Real.cos_pi_sub] using congrArg Neg.neg h.1
      exact Or.inr (Or.inr (inj hb' eq))
  · have h₁:=symmetric_collisions (neg_pos.mpr hx) ha' hb' he ga gb
    have h₂:=symmetric_collisions (neg_pos.mpr hx) hb' ha' (he.trans (add_comm _ _)) gb ga
    rintro (rfl|rfl|rfl|rfl)
    exacts [h₁.1,h₁.2,h₂.1,h₂.2]

theorem reflected_endpoints {D : PrimeFamily} (hD : Admissible D) {n : ℕ} (hn : Odd n)
    {q : ℝ} (hq : onGrid .minus n q) : -E D≠1+Real.cos q := by
  have h:=angle_endpoint_exclusion hD (Nat.pos_of_ne_zero (by rintro rfl;exact Nat.not_odd_zero hn))
    ((odd_shifted_grid hn q).mp hq)
  rw [Real.cos_pi_sub] at h
  intro he
  exact h.2 (by linarith)

theorem reflected_lower_exceptions {D : PrimeFamily} (hD : Admissible D) {n : ℕ} (hn : Odd n)
    (hd : n<particle D) (hpar : n%2=particle D%2) : -E D∉signedExceptions true n := by
  have hpos : 0<n := Nat.pos_of_ne_zero (by rintro rfl;exact Nat.not_odd_zero hn)
  intro hex
  rcases (signed_exceptions_eq hpos true _).mp hex with ⟨q,hq,h⟩|⟨q,t,hq,ht,h⟩
  · exact reflected_endpoints hD hn hq h
  · apply smaller_sums_excluded hD hpos hd hpar ((odd_shifted_grid hn q).mp hq) ((odd_shifted_grid hn t).mp ht)
    rw [Real.cos_pi_sub,Real.cos_pi_sub]
    linarith

theorem reflected_four_constants {D : PrimeFamily} (hD : Admissible D) (hx : E D<0) {m : ℕ}
    (hm : particle D=m+1) :
    (∑ q∈collisionCenters .minus (-E D) m,energyChartAmplitude (particle D) (Real.pi-theta D)
        ((-E D)*(1-Real.cos q*Real.cos (boundaryPhase (-E D) q))))=
      4*energyChartAmplitude (particle D) (Real.pi-theta D) (-H D) := by
  classical
  let a:=Real.pi-angle D.p D.a
  let b:=Real.pi-angle D.p D.b
  let S:=({a,-a,b,-b}:Finset ℝ)
  have hset : collisionCenters .minus (-E D) m=S := by
    ext q
    have he : isCollision .minus (-E D) (particle D) q ↔ q=a ∨ q= -a ∨ q=b ∨ q= -b := reflected_first_centers hD hx q
    rw [collisionCenters_mem,←hm,he]
    simp [a,b,S]
  have ha:=angle_between hD.2.2.1 hD.2.2.2.1
  have hb:=angle_between hD.2.2.2.2.1 hD.2.2.2.2.2.1
  have hapo : 0<a:=sub_pos.mpr ha.2
  have hbpo : 0<b:=sub_pos.mpr hb.2
  have hab : a≠b:=by
    intro hh
    have h₀:=four_distinct_angles hD
    have he : angle D.p D.a=angle D.p D.b:=by dsimp [a,b] at hh;linarith
    rw [he] at h₀
    simp [Finset.card_insert_of_notMem,show angle D.p D.b≠ -angle D.p D.b by linarith [hb.1]] at h₀
  have hc : S.card=4:=by
    simp [S,Finset.card_insert_of_notMem,hab,show a≠ -a by linarith,show b≠ -b by linarith,
      show a≠ -b by linarith,show -a≠b by linarith]
  have hlow:=(selected_energy_and_curvature hD).1
  have hu (q : ℝ) (hq : q∈S) :
      (-E D)*(1-Real.cos q*Real.cos (boundaryPhase (-E D) q))= -H D := by
    have hr : isCollision .minus (-E D) (m+1) q:=collisionCenters_mem.mp (by rw [hset];exact hq)
    have hcos:=(interior_phase (neg_pos.mpr hx) (by linarith) hr.1).2.2
    rw [hcos]
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at hq
    rcases hq with rfl|rfl|rfl|rfl <;> simp only [a,b,Real.cos_neg,Real.cos_pi_sub,E,H] <;> ring
  rw [hset,Finset.sum_congr rfl (fun q hq => congrArg _ (hu q hq)),Finset.sum_const,hc,nsmul_eq_mul]
  norm_num

theorem odd_critical_order {n : ℕ} (ho : Odd n) :
    (radialDerivativeOrder n:ℝ)=Negative.alpha n ∧ 4∣radialDerivativeOrder n := by
  obtain ⟨u,hu⟩:=ho
  have hu' : n^2=4*u*(u+1)+1:=by rw [hu];ring
  have hk : radialDerivativeOrder n=2*(u*(u+1)):=by
    unfold radialDerivativeOrder
    rw [hu',Nat.add_sub_cancel]
    have H : 4*u*(u+1)=2*(2*(u*(u+1))):=by ring
    rw [H,Nat.mul_div_cancel_left _ (by decide)]
  have he : 2∣u*(u+1):=by
    rcases Nat.even_or_odd u with h|h
    · exact dvd_mul_of_dvd_left (even_iff_two_dvd.mp h) _
    · exact dvd_mul_of_dvd_right (even_iff_two_dvd.mp h.add_one) _
  constructor
  · rw [hk,Negative.alpha,show (n:ℝ)^2=(4:ℝ)*u*(u+1)+1 by exact_mod_cast hu']
    push_cast
    ring
  · obtain ⟨v,hv⟩:=he
    exact ⟨v,by rw [hk,hv];ring⟩

theorem reflected_amplitude_phase {n : ℕ} (ho : Odd n) (θ X : ℝ) :
    (-1:ℂ)^n*conj (energyChartAmplitude n (Real.pi-θ) (-X))=energyChartAmplitude n θ X := by
  have hk := (odd_critical_order ho).1
  have hOdd : Odd (n^2):=by simpa only [pow_two] using ho.mul ho
  unfold energyChartAmplitude
  simp only [Real.sin_pi_sub,←hk,ofReal_natCast,Complex.cpow_natCast,map_div₀,map_mul,map_pow,
    map_inv₀,map_neg,map_one,Complex.conj_ofReal,Complex.conj_I,ofReal_neg,neg_mul,
    ho.neg_one_pow,hOdd.neg_pow,inv_neg]
  ring

end
end LinIsing.UISDC.Radial.Chart

/-! UISDC 1949–1955, 1989–2003. The n+2 cutoff, using the full
quantitative shell budget at n+2, makes every radial order through the
first singular order of n bounded. Identify the filtered absolute N-sum
with the one-dimensional parity enumeration of the true susceptibility. -/
namespace LinIsing.UISDC.Radial.Chart
noncomputable section
open Set Filter Complex Metric Asymptotics ISO EqualRatio
open IsingManuscript.UISDC
open scoped Topology BigOperators
set_option maxHeartbeats 1000000

def energyOnRadius (x : ℝ) (ζ : ℂ) (z : ℂ) := (x:ℂ)+radialDisplacement ζ z

theorem radius_enters_strip {x a b Y θ : ℝ} (ha : a<x) (hb : x<b) (hY : 0<Y) (hθ : 0<Real.sin θ) :
    let W:=energyOnRadius x (exp ((θ:ℂ)*I))
    Tendsto (fun t : ℝ => W (t:ℂ)) (𝓝[>] 0) (𝓝[Collar.strip a b Y] (x:ℂ)) ∧
      ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ),W (t:ℂ)∈Collar.inside a b Y := by
  intro W
  have h:=positive_radius_upper hθ
  have ht : Tendsto (fun t : ℝ => W (t:ℂ)) (𝓝[>] 0) (𝓝 (x:ℂ)) := by
    simpa only [W,energyOnRadius,add_zero] using (tendsto_const_nhds (x:=(x:ℂ))).add (h.mono_right nhdsWithin_le_nhds)
  have hlo : ∀ᶠ z : ℂ in 𝓝 (x:ℂ),a<z.re:=continuous_re.continuousAt (Ioi_mem_nhds ha)
  have hhi : ∀ᶠ z : ℂ in 𝓝 (x:ℂ),z.re<b:=continuous_re.continuousAt (Iio_mem_nhds hb)
  have him : ∀ᶠ z : ℂ in 𝓝 (x:ℂ),z.im<Y:=continuous_im.continuousAt (Iio_mem_nhds hY)
  have hbox:=hlo.and (hhi.and him)
  have hIn : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ),W (t:ℂ)∈Collar.inside a b Y := by
    filter_upwards [ht.eventually hbox,h.eventually self_mem_nhdsWithin] with t ht hpos
    have hh : 0<(W (t:ℂ)).im := by simpa [W,energyOnRadius,openUpper] using hpos
    exact ⟨⟨⟨ht.1.le,ht.2.1.le⟩,⟨hh.le,ht.2.2.le⟩⟩,hh⟩
  exact ⟨tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ht (hIn.mono (fun _ hh => hh.1)),hIn⟩

theorem actual_higher_energy_jets {x θ : ℝ} (hx : x∈Ioo 0 2 ∨ x∈Ioo (-2) 0) (hθ : 0<Real.sin θ)
    {n : ℕ} (hn : 2≤n) (high neg : Bool) (hp : n%2=1 ↔ high=true) :
    let W:=energyOnRadius x (exp ((θ:ℂ)*I))
    let T:=tailEnergy (physicalPhase high) (momentumCharacter neg) n
    ∀ j≤radialDerivativeOrder n,∃ l : ℂ,Tendsto (fun t : ℝ => iteratedDeriv j T (W (t:ℂ))) (𝓝[>] 0) (𝓝 l) := by
  intro W T
  obtain ⟨a,b,ha,hb,hI⟩ : ∃ a b : ℝ,a<x ∧ x<b ∧ ((0<a ∧ b<2) ∨ (-2<a ∧ b<0)) := by
    rcases hx with h|h
    · exact ⟨x/2,(x+2)/2,by linarith [h.1],by linarith [h.2],Or.inl ⟨by linarith [h.1],by linarith [h.2]⟩⟩
    · exact ⟨(-2+x)/2,x/2,by linarith [h.1],by linarith [h.2],Or.inr ⟨by linarith [h.1],by linarith [h.2]⟩⟩
  obtain ⟨Y,hY,_,_,hbudget⟩:=manuscript_isotropic_budget a b (ha.le.trans hb.le) hI (n+2) (by omega)
  obtain ⟨_,_,hS⟩:=hbudget neg
  obtain ⟨S,hjets,_⟩:=hS (some high)
  obtain ⟨ht,hin⟩:=radius_enters_strip ha hb hY hθ
  let U:=Collar.tail (some high) (n+2) (fun N => Angular.signedIsotropicCoefficient N neg)
  have hside {z : ℂ} (hz : z∈openUpper) : U=ᶠ[𝓝 z] T :=
    Filter.eventually_of_mem ((isOpen_lt continuous_const continuous_im).mem_nhds hz)
      (fun w hw => parity_tail_exact high neg (by omega) hp (Or.inl (show 0<w.im from hw).ne'))
  have hx₀ : (x:ℂ)∈Collar.strip a b Y := ⟨⟨by simpa using ha.le,by simpa using hb.le⟩,
    by simpa using And.intro (le_refl (0:ℝ)) hY.le⟩
  intro j hj
  obtain ⟨hC,hEq,_⟩:=hjets j (hj.trans (next_cutoff_budget n hn))
  refine ⟨S j (x:ℂ),((hC _ hx₀).tendsto.comp ht).congr' ?_⟩
  filter_upwards [hin] with t hf
  exact (hEq hf).trans ((hside hf.2).iteratedDeriv_eq j)

theorem actual_higher_radial_jets {x θ : ℝ} (hx : x∈Ioo 0 2 ∨ x∈Ioo (-2) 0) (hθ : 0<Real.sin θ)
    {n : ℕ} (hn : 2≤n) (high neg : Bool) (hp : n%2=1 ↔ high=true) :
    let W:=energyOnRadius x (exp ((θ:ℂ)*I))
    let T:=tailEnergy (physicalPhase high) (momentumCharacter neg) n
    ∀ j≤radialDerivativeOrder n,(fun t : ℝ => iteratedDeriv j (fun z => T (W z)) (t:ℂ))=O[𝓝[>] 0] (fun _ => (1:ℝ)) := by
  intro W T j hj
  have hW : AnalyticAt ℂ W 0:=analyticAt_const.add (radial_energy_analytic _)
  have hcast : Tendsto (fun t : ℝ => (t:ℂ)) (𝓝[>] 0) (𝓝 0):=by
    simpa only [ofReal_zero] using continuous_ofReal.continuousAt.tendsto.mono_left
      (show 𝓝[>] (0:ℝ)≤𝓝 0 from nhdsWithin_le_nhds)
  have hupper : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ),0<(W (t:ℂ)).im := by
    filter_upwards [(positive_radius_upper hθ).eventually self_mem_nhdsWithin] with t ht
    simpa [W,energyOnRadius,openUpper] using ht
  let B:=fun i => chainCoefficient (fun _ => (1:ℂ)) W j i
  have hcoef (i) : Tendsto (fun t : ℝ => B i (t:ℂ)) (𝓝[>] 0) (𝓝 (B i 0)) :=
    (chain_coefficient_analytic analyticAt_const hW j i).continuousAt.tendsto.comp hcast
  have hjet (i : ℕ) (hi : i∈Finset.range (j+1)) :
      (fun t : ℝ => B i (t:ℂ)*iteratedDeriv i T (W (t:ℂ)))=O[𝓝[>] 0] (fun _ => (1:ℝ)) := by
    obtain ⟨l,hl⟩:=actual_higher_energy_jets hx hθ hn high neg hp i ((Nat.le_of_lt_succ (Finset.mem_range.mp hi)).trans hj)
    exact ((hcoef i).mul hl).isBigO_one ℝ
  apply (IsBigO.sum (s:=Finset.range (j+1)) hjet).congr' _ EventuallyEq.rfl
  filter_upwards [hcast.eventually hW.eventually_analyticAt,hupper] with t ht hpos
  have H:=analytic_product_chain_jet (fun _ => (1:ℂ)) W T j analyticAt_const ht
    (tailEnergy_analytic _ _ _ _ (Or.inl hpos.ne'))
  simpa only [Finset.sum_apply,one_mul,B] using H.symm

end
end LinIsing.UISDC.Radial.Chart

/-! UISDC 1857–1910. The two physical sides of the odd prime family
and the acute even family use the same outward variable. The reflection
acts antiholomorphically on *both* the energy and the argument, so its
radial derivatives on the real outward line are conjugated without
an extra alternating derivative factor. -/
namespace LinIsing.UISDC.Radial.Chart
noncomputable section
open Set Filter Complex Metric Asymptotics ISO EqualRatio Arithmetic
open IsingManuscript.UISDC
open scoped Topology BigOperators ComplexConjugate
set_option maxHeartbeats 1300000

theorem reflected_radius (x θ : ℝ) (z : ℂ) :
    reflectedEnergy (energyOnRadius x (unitAngle θ) z)=
      energyOnRadius (-x) (unitAngle (Real.pi-θ)) (conj z) := by
  have he : conj (unitAngle θ)=(unitAngle θ)⁻¹:=by
    simp only [unitAngle,←Complex.exp_conj,map_mul,conj_ofReal,conj_I,mul_neg,Complex.exp_neg]
  rw [reflected_unit_angle,reflectedEnergy,energyOnRadius,energyOnRadius,
    radialDisplacement,radialDisplacement]
  simp only [map_add,map_sub,map_mul,map_div₀,map_inv₀,map_one,conj_ofReal,ofReal_neg,he,inv_neg,inv_inv]
  ring

theorem reflected_radial_jets {x θ : ℝ} (hθ : 0<Real.sin θ) (n : ℕ) (neg : Bool) :
    let F:=fun z => particleCoefficient (momentumCharacter neg) n (energyOnRadius x (unitAngle θ) z)
    let G:=fun z => particleCoefficient (momentumCharacter (reflectedMomentum n neg)) n
      (energyOnRadius (-x) (unitAngle (Real.pi-θ)) z)
    ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ),∀ j,iteratedDeriv j F (t:ℂ)=(-1:ℂ)^n*conj (iteratedDeriv j G (t:ℂ)) := by
  intro F G
  let W:=energyOnRadius x (unitAngle θ)
  have hW : AnalyticAt ℂ W 0 := analyticAt_const.add (radial_energy_analytic _)
  have hcast : Tendsto (fun t : ℝ => (t:ℂ)) (𝓝[>] 0) (𝓝 0):=by
    simpa only [ofReal_zero] using continuous_ofReal.continuousAt.tendsto.mono_left
      (show 𝓝[>] (0:ℝ)≤𝓝 0 from nhdsWithin_le_nhds)
  filter_upwards [hcast.eventually hW.eventually_analyticAt,(positive_radius_upper hθ).eventually self_mem_nhdsWithin]
    with t hWt ht
  have hU : W (t:ℂ)∈openUpper:=by simpa [W,energyOnRadius,openUpper,Arithmetic.unitAngle] using ht
  have he : F=ᶠ[𝓝 (t:ℂ)] (fun z => (-1:ℂ)^n*(conj ∘ G ∘ conj) z) := by
    filter_upwards [hWt.continuousAt.eventually ((isOpen_lt continuous_const continuous_im).mem_nhds hU)] with z hz
    have hr : reflectedEnergy (W z)∈slitEnergySet:=Or.inl (by simpa [reflectedEnergy] using (show 0<(W z).im from hz).ne')
    have H:=both_particle_upper_reflection hz n neg
    rw [signed_common_coefficient (Or.inl (show 0<(W z).im from hz).ne'),signed_common_coefficient hr] at H
    simpa only [F,G,W,reflected_radius,Function.comp_apply] using H
  intro j
  rw [he.iteratedDeriv_eq j,iteratedDeriv_const_mul_field,iterated_conjugated]
  simp

theorem conjugate_bound {F : ℝ→ℂ} {W : ℝ→ℝ} (c : ℂ) (h : F=O[𝓝[>] 0] W) :
    (fun t : ℝ => c*conj (F t))=O[𝓝[>] 0] W := by
  obtain ⟨K,hK⟩:=isBigO_iff.mp h
  apply IsBigO.of_bound (‖c‖*K)
  filter_upwards [hK] with t ht
  simpa [norm_mul,mul_assoc] using mul_le_mul_of_nonneg_left ht (norm_nonneg c)

theorem physical_prime_particle {D : PrimeFamily} (hD : Admissible D) :
    let n:=particle D
    let k:=radialDerivativeOrder n
    let ν:=(k:ℝ)+1-Negative.alpha n
    let F:=fun z : ℂ => particleCoefficient .plus n (energyOnRadius (E D) (zeta D) z)
    let L:=4*energyChartAmplitude n (theta D) (H D)
    ((fun t : ℝ => iteratedDeriv k F (t:ℂ)-L/(t^ν:ℝ))=O[𝓝[>] 0]
       (fun t => if ν=1 then 1+|Real.log t| else (1:ℝ))) ∧
    ∀ j<k,(fun t : ℝ => iteratedDeriv j F (t:ℂ))=O[𝓝[>] 0]
      (fun t => if ν=1 ∧ j+1=k then 1+|Real.log t| else (1:ℝ)) := by
  intro n k ν F L
  have hb:=selected_energy_and_curvature hD
  have hs:=(selected_zeta_data hD).2.2.1
  have hn:=selected_particle_ge hD
  let m:=n-1
  have hm : 0<m:=by dsimp [m,n];omega
  have hm' : n=m+1:=by dsimp [m];omega
  rcases lt_or_gt_of_ne hb.2.2.1 with hneg|hpos
  · have ho:=(reflected_admissible_angle hD hneg).2
    have hne : ¬Even n:=Nat.not_even_iff_odd.mpr ho
    have hr : reflectedMomentum n false=true := by simp [reflectedMomentum,hne]
    have hsc : 0<Real.sin (Real.pi-theta D):=by simpa using hs
    have H:=actual_particle_center_sum hm .minus (neg_pos.mpr hneg) (by linarith [hb.1]) hsc
      (fun q hq => reflected_endpoints hD (hm' ▸ ho) hq)
    have hs₄:=reflected_four_constants hD hneg hm'
    dsimp only at H
    rw [←hm'] at H
    rw [hs₄] at H
    have hjet:=reflected_radial_jets (x:=E D) hs n false
    dsimp only at hjet
    simp only [hr,momentumCharacter,Bool.false_eq_true,ite_false,ite_true] at hjet
    constructor
    · apply (conjugate_bound ((-1:ℂ)^n) H.1).congr' _ EventuallyEq.rfl
      filter_upwards [hjet] with t ht
      let G:=fun z => particleCoefficient .minus n (energyOnRadius (-E D) (unitAngle (Real.pi-theta D)) z)
      have htop : iteratedDeriv k F (t:ℂ)=(-1:ℂ)^n*conj (iteratedDeriv k G (t:ℂ)):=ht k
      change (-1:ℂ)^n*conj (iteratedDeriv k G (t:ℂ)-4*energyChartAmplitude n (Real.pi-theta D) (-Radial.H D)/(t^ν:ℝ))=
        iteratedDeriv k F (t:ℂ)-L/(t^ν:ℝ)
      rw [htop]
      simp only [map_sub,map_div₀,map_mul,map_ofNat,conj_ofReal,L,mul_sub]
      have hA : (-1:ℂ)^n*conj (energyChartAmplitude n (Real.pi-theta D) (-Radial.H D))=energyChartAmplitude n (theta D) (Radial.H D):=reflected_amplitude_phase ho _ _
      rw [←hA]
      ring
    · intro j hj
      exact (conjugate_bound ((-1:ℂ)^n) (H.2 j hj)).congr' (hjet.mono (fun t ht => (ht j).symm)) EventuallyEq.rfl
  · have H:=actual_particle_center_sum hm .plus hpos hb.2.1 hs
      (fun q hq => (angle_endpoint_exclusion hD (Nat.succ_pos m) hq).1)
    dsimp only at H
    rw [←hm'] at H
    rw [positive_four_constants hD hpos hm'] at H
    exact H

theorem all_four_to_physical (D : PrimeFamily) :
    pFactor D.high (zeta D)*(4*energyChartAmplitude (particle D) (theta D) (H D))=physicalAmplitude D := by
  have hζ : zeta D≠0:=Complex.exp_ne_zero _
  rw [physicalAmplitude,←energy_amplitude_phase]
  field_simp [pow_ne_zero _ hζ]

end
end LinIsing.UISDC.Radial.Chart

/-! UISDC 1902–1910, 1949–1955. Each genuinely smaller, selected
coefficient continues across the edge; this includes the shifted odd
grid on the negative-energy representative. The finite lower block,
the first particle and the n+2 tail then add to the unfiltered physical
series, including its complex jets on the exterior radial side. -/
namespace LinIsing.UISDC.Radial.Chart
noncomputable section
open Set Filter Complex Metric Asymptotics ISO Arithmetic EqualRatio
open IsingManuscript.UISDC
open scoped Topology BigOperators ComplexConjugate
set_option maxHeartbeats 1200000

theorem positive_cast_tendsto : Tendsto (fun t : ℝ => (t:ℂ)) (𝓝[>] 0) (𝓝 0) := by
  simpa only [ofReal_zero] using continuous_ofReal.continuousAt.tendsto.mono_left
    (show 𝓝[>] (0:ℝ)≤𝓝 0 from nhdsWithin_le_nhds)

theorem regular_signed_particle_radial {x θ : ℝ} (hx : 0<x) (hx' : x<2)
    (hθ : 0<Real.sin θ) (N : ℕ) (neg : Bool) (he : x∉signedExceptions neg N) (j : ℕ) :
    let W:=energyOnRadius x (unitAngle θ)
    (fun t : ℝ => iteratedDeriv j (fun z => particleCoefficient (momentumCharacter neg) N (W z)) (t:ℂ))
      =O[𝓝[>] 0] (fun _ => (1:ℝ)) := by
  intro W
  obtain ⟨G,R,hR,hG,hEq⟩:=signed_regular_coefficient neg hx hx' he
  have hW : AnalyticAt ℂ W 0:=analyticAt_const.add (radial_energy_analytic _)
  have hW0 : W 0=(x:ℂ):=by simp [W,energyOnRadius,radialDisplacement]
  have ha : AnalyticAt ℂ (fun z => G (W z)) 0:=(hG _ (mem_ball_self hR)).comp_of_eq hW hW0
  have h := regular_radial_bound ha j
  have hU:=positive_radius_upper hθ
  have hlim : Tendsto (fun t : ℝ => W (t:ℂ)) (𝓝[>] 0) (𝓝 (x:ℂ)):=hW0 ▸ hW.continuousAt.tendsto.comp positive_cast_tendsto
  apply h.congr' _ EventuallyEq.rfl
  filter_upwards [hlim.eventually (ball_mem_nhds _ hR),hU.eventually self_mem_nhdsWithin,
    positive_cast_tendsto.eventually hW.eventually_analyticAt] with t ht hpos hw
  have hside : W (t:ℂ)∈openUpper:=by simpa [W,energyOnRadius,openUpper,unitAngle,zeta] using hpos
  have hloc : (fun z => G (W z))=ᶠ[𝓝 (t:ℂ)] fun z => particleCoefficient (momentumCharacter neg) N (W z) := by
    filter_upwards [hw.continuousAt.eventually ((isOpen_ball.inter (isOpen_lt continuous_const continuous_im)).mem_nhds
      (show W (t:ℂ)∈ball (x:ℂ) R∩openUpper from ⟨ht,hside⟩))] with z hz
    exact (hEq hz).trans (signed_common_coefficient (Or.inl (show 0<(W z).im from hz.2).ne') N neg)
  exact hloc.iteratedDeriv_eq j

theorem selected_parity {D : PrimeFamily} (hD : Admissible D) :
    particle D%2=1 ↔ D.high=true := by
  by_cases h : D.high=true
  · simp [particle,h,Nat.odd_iff.mp (hD.1.odd_of_ne_two (by have := hD.2.1;omega))]
  · simp [particle,h]

theorem smaller_particle_radial {D : PrimeFamily} (hD : Admissible D) {N : ℕ}
    (hN : 0<N) (hbelow : N<particle D) (hp : N%2=particle D%2) (j : ℕ) :
    let W:=energyOnRadius (E D) (zeta D)
    (fun t : ℝ => iteratedDeriv j (fun z => particleCoefficient .plus N (W z)) (t:ℂ))
      =O[𝓝[>] 0] (fun _ => (1:ℝ)) := by
  intro W
  have he := selected_energy_and_curvature hD
  have hs:=(selected_zeta_data hD).2.2.1
  rcases lt_or_gt_of_ne he.2.2.1 with hn|hpos
  · have hn' := reflected_admissible_angle hD hn
    have ho : Odd N:=Nat.odd_iff.mpr (hp.trans (Nat.odd_iff.mp hn'.2))
    have hr : reflectedMomentum N false=true := by simp only [reflectedMomentum,ite_eq_right (Nat.not_even_iff_odd.mpr ho),Bool.not_false]
    have hb:=regular_signed_particle_radial (neg_pos.mpr hn) (by linarith [he.1])
      (by simpa only [Real.sin_pi_sub] using hs : 0<Real.sin (Real.pi-theta D)) N true
      (reflected_lower_exceptions hD ho hbelow hp) j
    have hjet:=reflected_radial_jets (x:=E D) hs N false
    simp only [hr,momentumCharacter] at hb hjet
    exact (conjugate_bound ((-1:ℂ)^N) hb).congr' (hjet.mono (fun t ht => (ht j).symm)) EventuallyEq.rfl
  · exact regular_signed_particle_radial hpos he.2.1 hs N false (smaller_plus_exceptions hD hN hbelow hp) j

def lowerParticleBlock (p : ISO.Phase) (n : ℕ) (w : ℂ) : ℂ :=
  ∑ i∈Finset.range (n+1),if particleNumber p i<n then particleCoefficient .plus (particleNumber p i) w else 0

theorem selected_particle_index {D : PrimeFamily} (hD : Admissible D) :
    ∃ i,particleNumber (physicalPhase D.high) i=particle D ∧ i≤particle D := by
  have hp:=hD.2.1
  have ho:=Nat.odd_iff.mp (hD.1.odd_of_ne_two (by omega))
  cases H:D.high with
  | true =>
    refine ⟨D.p/2,?_,?_⟩ <;> simp [physicalPhase,particle,H,particleNumber] <;> omega
  | false =>
    refine ⟨D.p-1,?_,?_⟩ <;> simp [physicalPhase,particle,H,particleNumber] <;> omega

theorem exact_three_blocks {D : PrimeFamily} (hD : Admissible D) {w : ℂ} (hw : w∈slitEnergySet) :
    let p:=physicalPhase D.high
    let n:=particle D
    fullEnergy p .plus w=lowerParticleBlock p n w+particleCoefficient .plus n w+tailEnergy p .plus n w := by
  intro p n
  obtain ⟨i,hi,hbound⟩:=selected_particle_index hD
  rw [physical_head_tail_split p .plus n hw]
  congr 1
  let V := fun k => particleCoefficient .plus (particleNumber p k) w
  have u (k) : (if n<particleNumber p k then 0 else V k)=
      (if particleNumber p k<n then V k else 0)+(if k=i then particleCoefficient .plus n w else 0) := by
    by_cases h:k=i
    · subst k
      change particleNumber p i=n at hi
      simp [hi,V]
    · have hh : particleNumber p k≠n:=fun hh => h (physical_phase_order_injective p (hh.trans hi.symm))
      rcases lt_or_gt_of_ne hh with H|H <;> simp [V,h,H,not_lt.mpr H.le]
  unfold finiteParticleHead lowerParticleBlock
  change (∑ k∈Finset.range (n+1),if n<particleNumber p k then 0 else V k)=_
  simp_rw [u]
  rw [Finset.sum_add_distrib]
  have hbi : ¬ n < i :=not_lt.mpr hbound
  simp [hbi,V]

theorem cast_complex_jets (f : ℂ→ℂ) {t : ℝ} (hf : AnalyticAt ℂ f (t:ℂ)) (j : ℕ) :
    iteratedDeriv j (fun s : ℝ => f (s:ℂ)) t=iteratedDeriv j f (t:ℂ) := by
  induction j generalizing t with
  | zero => rfl
  | succ j ih =>
    have he : iteratedDeriv j (fun s : ℝ => f (s:ℂ))=ᶠ[𝓝 t] (fun s : ℝ => iteratedDeriv j f (s:ℂ)) :=
      (continuous_ofReal.continuousAt.tendsto.eventually hf.eventually_analyticAt).mono (fun _ hh=>ih hh)
    rw [iteratedDeriv_succ,he.deriv_eq,iteratedDeriv_succ]
    exact (analytic_energy_derivative hf j).differentiableAt.hasDerivAt.comp_ofReal.deriv

theorem all_smaller_jets {D : PrimeFamily} (hD : Admissible D) (j : ℕ) :
    let n:=particle D
    let p:=physicalPhase D.high
    let W:=energyOnRadius (E D) (zeta D)
    (fun t : ℝ => iteratedDeriv j (fun z => lowerParticleBlock p n (W z)) (t:ℂ))
      =O[𝓝[>] 0] (fun _ => (1:ℝ)) := by
  intro n p W
  let F := fun i z => if particleNumber p i<n then particleCoefficient .plus (particleNumber p i) (W z) else 0
  have par (i) : particleNumber p i%2=n%2 := by
    have H:=selected_parity hD
    cases hc : D.high <;> simp [p,physicalPhase,particleNumber,hc] at H ⊢ <;> omega
  have hb (i : ℕ) (_ : i∈Finset.range (n+1)) :
      (fun t : ℝ => iteratedDeriv j (F i) (t:ℂ))=O[𝓝[>] 0] (fun _ => (1:ℝ)) := by
    by_cases H : particleNumber p i<n
    · simpa only [F,ite_eq_left H] using smaller_particle_radial hD (physical_phase_order_positive p i) H (par i) j
    · have hzero : F i=0 := by funext z;simp [F,H]
      simp only [hzero,iteratedDeriv_const_zero]
      exact isBigO_zero _ _
  have hSum:=IsBigO.sum (s:=Finset.range (n+1)) hb
  have hW : AnalyticAt ℂ W 0:=analyticAt_const.add (radial_energy_analytic _)
  have hθ:=(selected_zeta_data hD).2.2.1
  apply hSum.congr' _ EventuallyEq.rfl
  filter_upwards [positive_cast_tendsto.eventually hW.eventually_analyticAt,(positive_radius_upper hθ).eventually self_mem_nhdsWithin] with t hWt ht
  have hu : 0<(W (t:ℂ)).im:=by simpa [W,energyOnRadius,openUpper,unitAngle,zeta] using ht
  have hA (i : ℕ) : AnalyticAt ℂ (F i) (t:ℂ):=by
    by_cases H : particleNumber p i<n
    · simp only [F,ite_eq_left H]
      exact (physical_particle_slit_analytic (physical_phase_order_positive p i) .plus _ (Or.inl hu.ne')).comp hWt
    · simp only [F,ite_eq_right H]
      exact analyticAt_const
  simpa only [lowerParticleBlock,Finset.sum_apply,F] using
    (iteratedDeriv_fun_sum (I:=Finset.range (n+1)) (n:=j) (fun i _=>(hA i).contDiffAt)).symm

end
end LinIsing.UISDC.Radial.Chart

/-! UISDC 1902–1989. Reassemble the regular lower finite part, the
first singular coefficient and the n+2 tail on the full physical radial
ray. Analytic multiplication is performed before taking any derivative.
The error in freezing the leading prefactor is explicitly controlled
by its first increment (the borderline odd case costs a bounded term). -/
namespace LinIsing.UISDC.Radial.Chart
noncomputable section
open Set Filter Complex Metric Asymptotics ISO Arithmetic EqualRatio
open IsingManuscript.UISDC
open scoped Topology BigOperators
set_option maxHeartbeats 1300000

def radialWeight (ν t : ℝ) := if ν=1 then 1+|Real.log t| else 1

theorem first_to_full_raw {D : PrimeFamily} (hD : Admissible D) :
    let n:=particle D
    let k:=radialDerivativeOrder n
    let ν:=(k:ℝ)+1-Negative.alpha n
    let W:=energyOnRadius (E D) (zeta D)
    let f:=fun z => fullEnergy (physicalPhase D.high) .plus (W z)
    let L:=4*energyChartAmplitude n (theta D) (H D)
    ((fun t : ℝ => iteratedDeriv k f (t:ℂ)-L/(t^ν:ℝ))=O[𝓝[>] 0] radialWeight ν) ∧
      ∀ j<k,(fun t : ℝ => iteratedDeriv j f (t:ℂ))=O[𝓝[>] 0] radialWeight ν := by
  intro n k ν W f L
  let p:=physicalPhase D.high
  let low:=fun z => lowerParticleBlock p n (W z)
  let first:=fun z => particleCoefficient .plus n (W z)
  let tail:=fun z => tailEnergy p .plus n (W z)
  have hB:=selected_energy_and_curvature hD
  have hθ:=(selected_zeta_data hD).2.2.1
  have hn:=selected_particle_ge hD
  have hx : E D∈Ioo 0 2 ∨ E D∈Ioo (-2) 0:=
    (lt_or_gt_of_ne hB.2.2.1).elim (fun h => Or.inr ⟨hB.1,h⟩) (fun h => Or.inl ⟨h,hB.2.1⟩)
  have h₁:=physical_prime_particle hD
  have hT:=actual_higher_radial_jets hx hθ hn D.high false (selected_parity hD)
  have hW : AnalyticAt ℂ W 0:=analyticAt_const.add (radial_energy_analytic _)
  have hJ : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ),∀ j,iteratedDeriv j f (t:ℂ)=
      iteratedDeriv j low (t:ℂ)+iteratedDeriv j first (t:ℂ)+iteratedDeriv j tail (t:ℂ) := by
    filter_upwards [positive_cast_tendsto.eventually hW.eventually_analyticAt,
      (positive_radius_upper hθ).eventually self_mem_nhdsWithin] with t hWt ht
    have hu : 0<(W (t:ℂ)).im:=by simpa [W,energyOnRadius,openUpper,zeta] using ht
    have hw : W (t:ℂ)∈slitEnergySet:=Or.inl hu.ne'
    have hF : AnalyticAt ℂ first (t:ℂ):=(physical_particle_slit_analytic (by omega) .plus _ hw).comp hWt
    have hT' : AnalyticAt ℂ tail (t:ℂ):=(tailEnergy_analytic p .plus n _ hw).comp hWt
    have hL : AnalyticAt ℂ low (t:ℂ):=by
      unfold low lowerParticleBlock
      apply Finset.analyticAt_fun_sum
      intro i _
      by_cases H:particleNumber p i<n
      · simp only [ite_eq_left H];exact (physical_particle_slit_analytic (physical_phase_order_positive p i) .plus _ hw).comp hWt
      · simp only [ite_eq_right H];exact analyticAt_const
    have he : f=ᶠ[𝓝 (t:ℂ)] fun z => (low z+first z)+tail z :=
      (hWt.continuousAt.tendsto.eventually (slitEnergySet_open.mem_nhds hw)).mono
        (fun _ hz => exact_three_blocks hD hz)
    intro j
    rw [he.iteratedDeriv_eq j,iteratedDeriv_fun_add (f:=fun z => low z+first z) (g:=tail)
      (hL.add hF).contDiffAt hT'.contDiffAt,iteratedDeriv_fun_add hL.contDiffAt hF.contDiffAt]
  have hOne : (fun _ : ℝ => (1:ℝ))=O[𝓝[>] 0] radialWeight ν:=one_le_logweight (ν=1)
  constructor
  · have hb:=((all_smaller_jets hD k).trans hOne).add (h₁.1.add ((hT k le_rfl).trans hOne))
    apply hb.congr' _ EventuallyEq.rfl
    filter_upwards [hJ] with t ht
    change iteratedDeriv k low (t:ℂ)+(iteratedDeriv k first (t:ℂ)-L/(t^ν:ℝ)+iteratedDeriv k tail (t:ℂ))=iteratedDeriv k f (t:ℂ)-L/(t^ν:ℝ)
    rw [ht k]
    ring
  · intro j hj
    have hD' : (fun t : ℝ => if ν=1 ∧ j+1=k then 1+|Real.log t| else (1:ℝ))=O[𝓝[>] 0] radialWeight ν := by
      change _=O[𝓝[>] 0] (fun t : ℝ => if ν=1 then 1+|Real.log t| else 1)
      by_cases h:ν=1
      · by_cases h':j+1=k
        · simpa [h,h'] using (isBigO_refl (fun t : ℝ => 1+|Real.log t|) (𝓝[>] 0))
        · simp only [h',and_false,ite_false]
          exact hOne
      · simp only [h,false_and,ite_false];exact isBigO_refl _ _
    have hb:=(((all_smaller_jets hD j).trans hOne).add ((h₁.2 j hj).trans hD')).add ((hT j hj.le).trans hOne)
    apply hb.congr' _ EventuallyEq.rfl
    filter_upwards [hJ] with t ht
    change iteratedDeriv j low (t:ℂ)+iteratedDeriv j first (t:ℂ)+iteratedDeriv j tail (t:ℂ)=iteratedDeriv j f (t:ℂ)
    exact (ht j).symm

theorem exponent_le_one {n : ℕ} (hn : 0<n) : (radialDerivativeOrder n:ℝ)+1-Negative.alpha n≤1 := by
  have h : 2*radialDerivativeOrder n≤n^2-1:=by unfold radialDerivativeOrder;omega
  have h1 : 1≤n^2:=Nat.one_le_pow _ _ hn
  have q : (2:ℝ)*(radialDerivativeOrder n:ℝ)≤((n^2-1:ℕ):ℝ):=by exact_mod_cast h
  rw [Nat.cast_sub h1,Nat.cast_pow,Nat.cast_one] at q
  unfold Negative.alpha
  linarith

theorem analytic_prefactor_freeze {a : ℂ→ℂ} (ha : AnalyticAt ℂ a 0) {ν : ℝ} (hν : ν≤1) (A : ℂ) :
    (fun t : ℝ => (a (t:ℂ)-a 0)*A/(t^ν:ℝ))=O[𝓝[>] 0] (fun _ => (1:ℝ)) := by
  have hb:=ha.differentiableAt.isBigO_sub.comp_tendsto positive_cast_tendsto
  obtain ⟨C,hC,h⟩:=isBigO_iff'.mp hb
  apply IsBigO.of_bound (C*‖A‖)
  filter_upwards [h,Ioo_mem_nhdsGT zero_lt_one] with t ht hT
  have hh : ‖a (t:ℂ)-a 0‖≤C*t:=by simpa only [Function.comp_apply,sub_zero,Complex.norm_real,Real.norm_of_nonneg hT.1.le] using ht
  have hp:0<t^ν:=Real.rpow_pos_of_pos hT.1 _
  have hpow : t≤t^ν:=by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hT.1 hT.2.le hν
  simp only [norm_div,norm_mul,Complex.norm_real,Real.norm_of_nonneg hp.le,norm_one,mul_one]
  apply (div_le_iff₀ hp).mpr
  exact (mul_le_mul_of_nonneg_right (hh.trans (mul_le_mul_of_nonneg_left hpow hC.le)) (norm_nonneg A)).trans_eq (by ring)

theorem regular_unit_product_top {a f : ℂ→ℂ} (ha : AnalyticAt ℂ a 0) (k : ℕ) {ν : ℝ} (hν : ν≤1) (A : ℂ)
    (hf : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ),AnalyticAt ℂ f (t:ℂ))
    (htop : (fun t : ℝ => iteratedDeriv k f (t:ℂ)-A/(t^ν:ℝ))=O[𝓝[>] 0] radialWeight ν)
    (hlow : ∀ j<k,(fun t : ℝ => iteratedDeriv j f (t:ℂ))=O[𝓝[>] 0] radialWeight ν) :
    (fun t : ℝ => iteratedDeriv k (fun z => a z*f z) (t:ℂ)-(a 0*A)/(t^ν:ℝ))=O[𝓝[>] 0] radialWeight ν := by
  let B:=fun j => chainCoefficient a id k j
  have hb (j : ℕ) : (fun t : ℝ => B j (t:ℂ))=O[𝓝[>] 0] (fun _ => (1:ℝ)) :=
    (((chain_coefficient_analytic ha analyticAt_id k j).continuousAt.tendsto.comp positive_cast_tendsto).isBigO_one ℝ)
  have hA: (fun t : ℝ => a (t:ℂ))=O[𝓝[>] 0] (fun _ => (1:ℝ)) :=
    (ha.continuousAt.tendsto.comp positive_cast_tendsto).isBigO_one ℝ
  have H (j) (hj : j∈Finset.range k) :
      (fun t : ℝ => B j (t:ℂ)*iteratedDeriv j f (t:ℂ))=O[𝓝[>] 0] radialWeight ν := by
    simpa only [Pi.mul_apply,one_mul] using (hb j).mul (hlow j (Finset.mem_range.mp hj))
  have hp : (fun t : ℝ => a (t:ℂ)*(iteratedDeriv k f (t:ℂ)-A/(t^ν:ℝ)))=O[𝓝[>] 0] radialWeight ν := by
    simpa only [Pi.mul_apply,one_mul] using hA.mul htop
  have hd:=(analytic_prefactor_freeze ha hν A).trans (one_le_logweight (ν=1))
  have hs:=((IsBigO.sum (s:=Finset.range k) H).add hp).add hd
  apply hs.congr' _ EventuallyEq.rfl
  filter_upwards [hf,positive_cast_tendsto.eventually ha.eventually_analyticAt] with t hft hat
  have he:=analytic_product_chain_jet a id f k hat analyticAt_id hft
  simp only [id_eq] at he
  rw [he,Finset.sum_range_succ,
    chain_coefficient_leading,(hasDerivAt_id (t:ℂ)).deriv,one_pow,mul_one]
  simp only [Finset.sum_apply,B]
  ring

end
end LinIsing.UISDC.Radial.Chart

/-! UISDC 1902–1989. The full exterior susceptibility on the actual
outward radius, with the physical unit, exact four-center phase and
sharp two-radius Taylor alternatives. -/
namespace LinIsing.UISDC.Radial.Chart
noncomputable section
open Set Filter Complex Metric Asymptotics ISO Arithmetic EqualRatio
open IsingManuscript.UISDC
open scoped Topology BigOperators ContDiff
set_option maxHeartbeats 1200000

def outward (ζ : ℂ) (z : ℂ) := (1+z)*ζ

def radiusSeries (D : PrimeFamily) (z : ℂ) :=
  fullEnergy (physicalPhase D.high) .plus (energyOnRadius (E D) (zeta D) z)

def radiusPrefactor (D : PrimeFamily) (z : ℂ) := pFactor D.high (outward (zeta D) z)

theorem selected_energy_trace {D : PrimeFamily} (hD : Admissible D) :
    (E D:ℂ)=zeta D+(zeta D)⁻¹ := by
  have hx:=selected_energy_and_curvature hD
  have hc : Real.cos (theta D)=E D/2:=Real.cos_arccos (by linarith [hx.1]) (by linarith [hx.2.1])
  change _=unitAngle _+(unitAngle _)⁻¹
  rw [unitAngle_trace,hc]
  push_cast
  ring

theorem selected_temperature_energy {D : PrimeFamily} (hD : Admissible D)
    {z : ℂ} (hz : 1+z≠0) : energyOnRadius (E D) (zeta D) z=energy (outward (zeta D) z) := by
  rw [energyOnRadius,selected_energy_trace hD]
  exact radial_energy_exact hz

theorem selected_unit_norm (D : PrimeFamily) : ‖zeta D‖=1:=norm_exp_ofReal_mul_I _

theorem positive_outward_norm (D : PrimeFamily) {t : ℝ} (ht : 0<t) :
    ‖outward (zeta D) (t:ℂ)‖=1+t := by
  rw [outward,norm_mul,selected_unit_norm,mul_one,←Complex.ofReal_one,←Complex.ofReal_add,
    Complex.norm_real,Real.norm_of_nonneg (by linarith : 0≤1+t)]

theorem physical_prefactor_literal (high : Bool) : pFactor high=
    fun z => (if high then z else 1)*ISO.prefactor .low z := by
  funext z
  simp only [pFactor,ISO.prefactor,inv_pow,one_div]

theorem multiplier_analytic (high : Bool) {z : ℂ} (hz : AnalyticAt ℂ (ISO.prefactor .low) z) :
    AnalyticAt ℂ (pFactor high) z := by
  rw [physical_prefactor_literal]
  cases high
  · exact analyticAt_const.mul hz
  · exact analyticAt_id.mul hz

theorem radial_prefactor_zero {D : PrimeFamily} (hD : Admissible D) :
    AnalyticAt ℂ (radiusPrefactor D) 0 := by
  have hz : offUnitAxes (zeta D):=⟨selected_unit_norm D,(selected_zeta_data hD).2.2.2⟩
  have h : AnalyticAt ℂ (pFactor D.high) (outward (zeta D) 0):=by
    simpa only [outward,add_zero,one_mul] using multiplier_analytic D.high (physical_prefactor_unit .low hz).1
  exact h.comp ((analyticAt_const.add analyticAt_id).mul analyticAt_const)

theorem radius_at_positive {D : PrimeFamily} (hD : Admissible D) {t : ℝ} (ht : 0<t) :
    AnalyticAt ℂ (radiusSeries D) (t:ℂ) ∧ AnalyticAt ℂ (radiusPrefactor D) (t:ℂ) ∧
      g D t=radiusPrefactor D (t:ℂ)*radiusSeries D (t:ℂ) := by
  let u:=outward (zeta D) (t:ℂ)
  have hext : 1<‖u‖ := by rw [show ‖u‖=1+t from positive_outward_norm D ht];linarith
  have hu : u≠0:=norm_pos_iff.mp (zero_lt_one.trans hext)
  have hdom : u∈complexDomain .low:=hext
  have ho : 1+(t:ℂ)≠0:=by exact_mod_cast (show 1+t≠0 by linarith)
  have hE:=selected_temperature_energy hD ho
  have hslit := energy_mem_slit hu hext.ne'
  have hΩ : AnalyticAt ℂ (energyOnRadius (E D) (zeta D)) (t:ℂ):=by
    unfold energyOnRadius radialDisplacement
    fun_prop (disch := exact ho)
  have hW : AnalyticAt ℂ (fullEnergy (physicalPhase D.high) .plus) (energyOnRadius (E D) (zeta D) (t:ℂ)):=
    fullEnergy_analytic _ _ _ (hE ▸ hslit)
  have hP:=multiplier_analytic D.high (physical_prefactor_analytic_domain .low hdom hu)
  refine ⟨hW.comp hΩ,hP.comp (f:=outward (zeta D)) ((analyticAt_const.add analyticAt_id).mul analyticAt_const),?_⟩
  unfold g exteriorPhysical radiusPrefactor radiusSeries fullEnergy
  rw [hE]
  apply congrArg (fun V : ℂ => pFactor D.high u*V)
  apply tsum_congr
  intro i
  exact (signed_common_coefficient hslit _ false).trans (by rw [same_parity_number];rfl)

theorem actual_full_radial_top {D : PrimeFamily} (hD : Admissible D) :
    let k:=radialDerivativeOrder (particle D)
    let ν:=(k:ℝ)+1-Negative.alpha (particle D)
    (∀ t : ℝ,0<t→ContDiffAt ℝ ∞ (g D) t) ∧
      radialRemainder (fun t : ℝ => iteratedDeriv k (g D) t-physicalAmplitude D/(t^ν:ℝ)) (radialWeight ν) := by
  intro k ν
  let a:=radiusPrefactor D
  let f:=radiusSeries D
  let L:=4*energyChartAmplitude (particle D) (theta D) (H D)
  let F:=fun z : ℂ => a z*f z
  have same (t : ℝ) (ht : 0<t) : g D=ᶠ[𝓝 t] (fun x : ℝ => F (x:ℂ)) :=
    Filter.eventually_of_mem (Ioi_mem_nhds ht) (fun _ hx => (radius_at_positive hD hx).2.2)
  have ana (t : ℝ) (ht : 0<t) : AnalyticAt ℂ F (t:ℂ):=
    (radius_at_positive hD ht).2.1.mul (radius_at_positive hD ht).1
  constructor
  · intro t ht
    have he : ContDiffAt ℝ ∞ F (t:ℂ):=((ana t ht).contDiffAt (n:=∞)).restrict_scalars ℝ
    exact (he.comp t Complex.ofRealCLM.contDiff.contDiffAt).congr_of_eventuallyEq (same t ht)
  · have hb:=first_to_full_raw hD
    have hf : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ),AnalyticAt ℂ f (t:ℂ):=
      Filter.eventually_of_mem self_mem_nhdsWithin (fun _ ht => (radius_at_positive hD ht).1)
    have hn:=selected_particle_ge hD
    have h:=regular_unit_product_top (a:=a) (f:=f) (radial_prefactor_zero hD) k
      (exponent_le_one (by omega : 0<particle D)) L hf hb.1 hb.2
    apply h.congr' _ EventuallyEq.rfl
    filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with t ht
    rw [(same t ht).iteratedDeriv_eq k,cast_complex_jets F (ana t ht) k]
    have hA : a 0*L=physicalAmplitude D:=by
      simpa only [a,radiusPrefactor,outward,add_zero,one_mul,L] using all_four_to_physical D
    rw [hA]

theorem even_radial_exponent {n : ℕ} (hn : 0<n) (he : Even n) :
    (radialDerivativeOrder n:ℝ)+1-Negative.alpha n=1/2 := by
  obtain ⟨v,hv⟩:=he
  have hsq : n^2=4*v^2:=by rw [hv];ring
  have hvpos : 0<v:=by omega
  have hpos : 0<v^2:=pow_pos hvpos _
  have hk : radialDerivativeOrder n+1=2*v^2:=by unfold radialDerivativeOrder;rw [hsq];omega
  have hk' : (radialDerivativeOrder n:ℝ)+1=2*(v:ℝ)^2:=by exact_mod_cast hk
  have hs : (n:ℝ)^2=4*(v:ℝ)^2:=by exact_mod_cast hsq
  unfold Negative.alpha
  linarith

theorem manuscript_sharp_radial : sharpRadialTarget := by
  intro D hD
  obtain ⟨hc,hA⟩:=selected_amplitudes_ne_zero hD
  obtain ⟨hF,hT⟩:=actual_full_radial_top hD
  have hp:=hD.2.1
  have hn : 11≤particle D := by unfold particle;split <;> omega
  have hsq : 121≤(particle D)^2:=by nlinarith only [hn]
  have hk : 2≤radialDerivativeOrder (particle D):=by unfold radialDerivativeOrder;omega
  refine ⟨hc,hA,?_⟩
  cases H:D.high with
  | true =>
    simp only [ite_true]
    have hodd:=Nat.odd_iff.mpr ((selected_parity hD).mpr H)
    have hν : (radialDerivativeOrder (particle D):ℝ)+1-Negative.alpha (particle D)=1:=by
      rw [(odd_critical_order hodd).1];ring
    apply manuscript_high_from_top D hk hA hF
    rw [hν] at hT
    simpa only [show radialWeight 1=(fun t : ℝ => 1+|Real.log t|) by funext t;simp [radialWeight],Real.rpow_one] using hT
  | false =>
    simp only [Bool.false_eq_true,ite_false]
    have he : Even (particle D):=by rw [particle,H];simp
    have hν:=even_radial_exponent (by omega : 0<particle D) he
    apply manuscript_low_from_top D (by omega) hA hF
    rw [hν] at hT
    simpa only [show radialWeight (1/2)=(fun _ : ℝ => 1) by funext t;norm_num [radialWeight],←Real.sqrt_eq_rpow] using hT

end
end LinIsing.UISDC.Radial.Chart

