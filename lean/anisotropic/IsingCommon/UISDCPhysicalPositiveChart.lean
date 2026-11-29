import IsingCommon.UISDCNoncollinearWeight
import IsingCommon.UISDCLocalDensityScalarLogs
import IsingCommon.UISDCLocalScalarTaylor
import IsingCommon.UISDCLocalManuscriptCollision
import IsingCommon.UISDCLocalPhysicalDensity
import IsingCommon.UISDCLocalResidueCenter

/-! Constrained physical periods on a regular noncollinear face.
The energy germ, independent angular measure and compatible branches are fixed throughout. -/

/- UISDCNoncollinearScalarPeriod -/

/-! The actual scalar arcosh germ at a positive edge. In the independent
variable 1-cos q its first jet has an O((|u|+|1-cos q|)^2) remainder;
the even filled sine supplies the required fourth angular order. -/
noncomputable section
namespace LinIsing.UISDC.Noncollinear
open Set Filter Metric Complex Negative
open scoped Topology BigOperators

def cosQuotient (q : ℂ) : ℂ := 2*sineHalfDiv q^2

theorem physical_cos_quotient (q : ℂ) : 1-cos q=q^2*cosQuotient q := by
  have h := Complex.cos_two_mul_eq_one_sub (q/2)
  rw [show 2*(q/2)=q by ring,←sineHalfDiv_mul] at h
  unfold cosQuotient
  rw [h]
  ring

theorem cos_quartic_estimate :
    ∃ C>0,∀ᶠ q : ℂ in 𝓝 0,‖1-cos q‖≤C*‖q‖^2 ∧
      ‖1-cos q-q^2/2‖≤C*‖q‖^4 := by
  have ha : AnalyticAt ℂ cosQuotient 0 :=
    analyticAt_const.mul ((sineHalfDiv_analytic _ (mem_univ _)).pow 2)
  have he : deriv cosQuotient 0=0 := deriv_zero_of_even ha.differentiableAt (fun z=>by simp [cosQuotient,sineHalfDiv_even])
  have hv : cosQuotient 0=1/2 := by simp [cosQuotient,sineHalfDiv_zero];norm_num
  obtain ⟨r,K,hr,hK,_,hb⟩ := analytic_scalar_quadratic_of_deriv_zero ha he
  let C := max K 2
  refine ⟨C,hK.trans_le (le_max_left _ _),?_⟩
  have hh : ∀ᶠ q : ℂ in 𝓝 0,‖cosQuotient q‖<2 := ha.continuousAt.norm.eventually
    (Iio_mem_nhds (by change ‖cosQuotient 0‖<2;rw [hv];norm_num))
  filter_upwards [ball_mem_nhds (0:ℂ) hr,hh] with q hq hnorm
  have h := hb q hq
  rw [hv,sub_zero] at h
  constructor
  · rw [physical_cos_quotient,norm_mul,norm_pow,mul_comm]
    exact mul_le_mul_of_nonneg_right (hnorm.le.trans (le_max_right _ _)) (sq_nonneg _)
  · rw [physical_cos_quotient,show q^2*cosQuotient q-q^2/2=(cosQuotient q-1/2)*q^2 by ring,norm_mul,norm_pow]
    calc _≤(K*‖q‖^2)*‖q‖^2 := mul_le_mul_of_nonneg_right h (sq_nonneg _)
         _ = K*‖q‖^4 := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)

def edgeIncrement (φ : ℝ) (B : ℂ→ℂ) (x : ℂ × ℂ) : ℂ :=
  arcoshLift ((Real.cos φ:ℂ)+x.1+B ((Real.cos φ:ℂ)+x.1)*x.2)

theorem edge_increment_analytic {φ : ℝ} (h₀ : 0<φ) (hπ : φ<Real.pi) {B : ℂ→ℂ}
    (hB : AnalyticAt ℂ B (Real.cos φ:ℂ)) : AnalyticAt ℂ (edgeIncrement φ B) 0 := by
  let b : ℂ := Real.cos φ
  have ht : AnalyticAt ℂ (fun x : ℂ × ℂ=>b+x.1) 0 := analyticAt_const.add analyticAt_fst
  have hB' : AnalyticAt ℂ (fun x : ℂ × ℂ=>B (b+x.1)) 0 := hB.comp_of_eq ht (by simp [b])
  exact (arcoshLift_analytic_at_angle h₀ hπ).comp_of_eq (ht.add (hB'.mul analyticAt_snd)) (by simp)

theorem edge_increment_gradient {φ : ℝ} (h₀ : 0<φ) (hπ : φ<Real.pi) {B : ℂ→ℂ}
    (hB : AnalyticAt ℂ B (Real.cos φ:ℂ)) (u v : ℂ) :
    fderiv ℂ (edgeIncrement φ B) 0 (u,v)=
      (-I/(Real.sin φ:ℂ))*(u+B (Real.cos φ:ℂ)*v) := by
  let b : ℂ := Real.cos φ
  let path := fun t : ℂ=>(t*u,t*v)
  have pu : HasDerivAt (fun t : ℂ=>t*u) u 0 := by simpa using (hasDerivAt_id (0:ℂ)).mul_const u
  have pv : HasDerivAt (fun t : ℂ=>t*v) v 0 := by simpa using (hasDerivAt_id (0:ℂ)).mul_const v
  have hpath : HasDerivAt path (u,v) 0 := pu.prodMk pv
  have ht := pu.const_add b
  have hg := (edge_increment_analytic h₀ hπ hB).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hpath (by ext <;> simp [path])
  have hb := hB.differentiableAt.hasDerivAt.comp_of_eq 0 ht (by simp [b])
  have hi := ht.add (hb.mul pv)
  have h := (arcoshLift_derivatives h₀ hπ).1.comp_of_eq 0 hi (by simp [b])
  simpa only [Function.comp_apply,zero_mul,mul_zero,add_zero,zero_add] using hg.unique h

theorem edge_increment_estimate {φ : ℝ} (h₀ : 0<φ) (hπ : φ<Real.pi) {B : ℂ→ℂ}
    (hB : AnalyticAt ℂ B (Real.cos φ:ℂ)) :
    ∃ M>0,∀ᶠ p : ℂ × ℂ in 𝓝 0,
      ‖edgeIncrement φ B p-(φ:ℂ)*I-(-I/(Real.sin φ:ℂ))*(p.1+B (Real.cos φ:ℂ)*p.2)‖≤M*‖p‖^2 := by
  have ha := edge_increment_analytic h₀ hπ hB
  obtain ⟨r,M,hr,hM,_,_,hrem⟩ := analytic_joint_uniform_estimates ha
  refine ⟨M,hM,?_⟩
  filter_upwards [ball_mem_nhds (0:ℂ × ℂ) hr] with p hp
  have h := hrem 0 (mem_ball_self hr) p hp
  have he : edgeIncrement φ B 0=(φ:ℂ)*I := by simpa only [edgeIncrement,Prod.fst_zero,Prod.snd_zero,mul_zero,add_zero] using arcoshLift_at_angle h₀ hπ
  rw [he,sub_zero] at h
  simpa only [edge_increment_gradient h₀ hπ hB p.1 p.2] using h

end LinIsing.UISDC.Noncollinear

end

/- UISDCPositiveDispersion -/

/-! Equation at the positive collision in 1714–1720. Both complex
variables are allowed to vary in the same neighborhood. -/
noncomputable section
namespace LinIsing.UISDC.Noncollinear
open Set Filter Metric Complex Negative
open scoped Topology

theorem positive_dispersion_taylor {φ : ℝ} (h₀ : 0<φ) (hπ : φ<Real.pi) {B : ℂ→ℂ}
    (hB : AnalyticAt ℂ B (Real.cos φ:ℂ)) :
    let b : ℂ := Real.cos φ
    let d : ℂ := -I/(Real.sin φ:ℂ)
    ∃ K>0,∀ᶠ x : ℂ × ℂ in 𝓝 0,
      ‖gamma false (b+x.1) (B (b+x.1)) x.2-(φ:ℂ)*I-d*(x.1+B b*x.2^2/2)‖≤
        K*(‖x.1‖^2+‖x.1‖*‖x.2‖^2+‖x.2‖^4) := by
  let b : ℂ := Real.cos φ
  let d : ℂ := -I/(Real.sin φ:ℂ)
  obtain ⟨C,hC,hcos⟩ := cos_quartic_estimate
  obtain ⟨M,hM,hH⟩ := edge_increment_estimate h₀ hπ hB
  let t := fun x : ℂ × ℂ=>(x.1,1-cos x.2)
  have ht : Tendsto t (𝓝 0) (𝓝 0) := by
    have hc : Continuous t := continuous_fst.prodMk (continuous_const.sub (Complex.continuous_cos.comp continuous_snd))
    have h : t 0=0:=by ext <;> simp [t]
    have H := (hc.continuousAt (x:=(0:ℂ × ℂ))).tendsto
    rwa [h] at H
  let K := M+M*C^2+‖d*B b‖*C+1
  have hK : 0<K := by dsimp only [K];positivity
  refine ⟨K,hK,?_⟩
  filter_upwards [ht.eventually hH,continuous_snd.continuousAt.tendsto.eventually hcos] with x h₁ h₂
  let q := x.2
  let u := x.1
  let v := 1-cos q
  have hnorm : ‖(u,v)‖^2≤‖u‖^2+C^2*‖q‖^4 := by
    change (max ‖u‖ ‖v‖)^2≤_
    rcases le_total ‖u‖ ‖v‖ with h|h
    · rw [max_eq_right h]
      have hsq := pow_le_pow_left₀ (norm_nonneg v) h₂.1 2
      nlinarith only [hsq,sq_nonneg ‖u‖]
    · rw [max_eq_left h]
      exact le_add_of_nonneg_right (by positivity)
  let R := edgeIncrement φ B (u,v)-(φ:ℂ)*I-d*(u+B b*v)
  have e : gamma false (b+u) (B (b+u)) q-(φ:ℂ)*I-d*(u+B b*q^2/2)=R+(d*B b)*(v-q^2/2) := by
    change _=edgeIncrement φ B (u,v)-(φ:ℂ)*I-d*(u+B b*v)+(d*B b)*(v-q^2/2)
    have he : gamma false (b+u) (B (b+u)) q=edgeIncrement φ B (u,v) := by rfl
    rw [he]
    ring
  rw [show x.1=u from rfl,show x.2=q from rfl,e]
  apply (norm_add_le _ _).trans
  rw [norm_mul]
  have hr : ‖R‖≤M*(‖u‖^2+C^2*‖q‖^4) := h₁.trans (mul_le_mul_of_nonneg_left hnorm hM.le)
  have hq := mul_le_mul_of_nonneg_left h₂.2 (norm_nonneg (d*B b))
  apply (add_le_add hr hq).trans
  have hku : M≤K := by dsimp only [K]; nlinarith only [mul_nonneg hM.le (sq_nonneg C),mul_nonneg (norm_nonneg (d*B b)) hC.le]
  have hkq : M*C^2+‖d*B b‖*C≤K := by dsimp only [K];linarith only [hM]
  have hrest : 0≤K*(‖u‖*‖q‖^2) := by positivity
  nlinarith only [mul_le_mul_of_nonneg_right hku (sq_nonneg ‖u‖),
    mul_le_mul_of_nonneg_right hkq (pow_nonneg (norm_nonneg q) 4),hrest]

end LinIsing.UISDC.Noncollinear

end

/- UISDCPositiveChart -/

/-! The local positive-edge integrand in the zero-total-momentum chart.
The transfer-product pole and all angular pair zeros are removed separately.
The density factorization below retains their signs and applies even when
several angle labels coincide. -/
namespace LinIsing.UISDC.Noncollinear
noncomputable section
open Set Filter Metric Complex Asymptotics Negative
open IsingBulk.AnisoF002.NegativeHT IsingBulk.AnisoF002.Isotropic BoundaryJets.Appendix
open scoped Topology BigOperators

abbrev CollisionVariables (n : ℕ) := ℂ × zeroSumDisplacements n

def collisionGamma {n : ℕ} (φ : ℝ) (B : ℂ→ℂ) (i : Fin n) (p : CollisionVariables n) : ℂ :=
  gamma false ((Real.cos φ:ℂ)+p.1) (B ((Real.cos φ:ℂ)+p.1)) (p.2.1 i)

def phaseIncrement {n : ℕ} (φ : ℝ) (B : ℂ→ℂ) (p : CollisionVariables n) : ℂ :=
  (∑ i,collisionGamma φ B i p)-(n:ℂ)*((φ:ℂ)*I)

def positiveDenominator {n : ℕ} (φ : ℝ) (B : ℂ→ℂ) (p : CollisionVariables n) : ℂ :=
  I*(Real.sin φ:ℂ)*phaseIncrement φ B p

theorem gamma_center {n : ℕ} (i : Fin n) {φ : ℝ} (h₀ : 0<φ) (hπ : φ<Real.pi) (B : ℂ→ℂ) :
    collisionGamma φ B i 0=(φ:ℂ)*I := by
  simpa [collisionGamma,gamma,W,endpoint] using arcoshLift_at_angle h₀ hπ

theorem phase_center {n : ℕ} {φ : ℝ} (h₀ : 0<φ) (hπ : φ<Real.pi) (B : ℂ→ℂ) :
    phaseIncrement (n:=n) φ B 0=0 := by
  simp [phaseIncrement,gamma_center _ h₀ hπ]

theorem coordinate_analytic (n : ℕ) (i : Fin n) :
    AnalyticAt ℂ (fun p : CollisionVariables n=>p.2.1 i) 0 :=
  ((ContinuousLinearMap.proj i).comp ((zeroSumDisplacements n).subtypeL.comp
    (ContinuousLinearMap.snd ℂ ℂ (zeroSumDisplacements n)))).analyticAt _

theorem gamma_analytic_center {n : ℕ} (i : Fin n) {φ : ℝ} (h₀ : 0<φ) (hπ : φ<Real.pi)
    {B : ℂ→ℂ} (hB : AnalyticAt ℂ B (Real.cos φ:ℂ)) :
    AnalyticAt ℂ (collisionGamma φ B i) 0 := by
  let z := fun p : CollisionVariables n=>(Real.cos φ:ℂ)+p.1
  have hz : AnalyticAt ℂ z 0 := analyticAt_const.add analyticAt_fst
  have he : z 0=(Real.cos φ:ℂ) := by simp [z]
  have hb := hB.comp_of_eq hz he
  have hw : AnalyticAt ℂ (fun p : CollisionVariables n=>W false (z p) (B (z p)) (p.2.1 i)) 0 :=
    hz.add (hb.mul (analyticAt_const.sub (Complex.analyticAt_cos.comp (coordinate_analytic n i))))
  exact (arcoshLift_analytic_at_angle h₀ hπ).comp_of_eq hw (by simp [W,endpoint])

theorem phase_analytic_center {n : ℕ} {φ : ℝ} (h₀ : 0<φ) (hπ : φ<Real.pi) {B : ℂ→ℂ}
    (hB : AnalyticAt ℂ B (Real.cos φ:ℂ)) : AnalyticAt ℂ (phaseIncrement (n:=n) φ B) 0 :=
  (Finset.analyticAt_fun_sum _ (fun i _=>gamma_analytic_center i h₀ hπ hB)).sub analyticAt_const

/-- The scalar cancellation of (1+Z)/(1-Z), normalized to value 2. -/
def phaseUnit (s : ℂ) : ℂ := (1+exp (-s))/(-dslope (fun z : ℂ=>exp (-z)) 0 s)

theorem phaseUnit_zero : phaseUnit 0=2 := by
  have hd : deriv (fun z : ℂ=>exp (-z)) 0= -1 := by
    simpa using ((hasDerivAt_id (0:ℂ)).neg.cexp.deriv)
  norm_num [phaseUnit,dslope_same,hd]

theorem phaseUnit_analytic : AnalyticAt ℂ phaseUnit 0 := by
  let f := fun z : ℂ=>exp (-z)
  have hf : Differentiable ℂ f := Complex.differentiable_exp.comp differentiable_neg
  have hd : dslope f 0 0= -1 := by simpa [dslope_same,f] using ((hasDerivAt_id (0:ℂ)).neg.cexp.deriv)
  have hP : AnalyticAt ℂ (dslope f 0) 0 :=
    ((differentiableOn_dslope (univ_mem (α:=ℂ))).mpr hf.differentiableOn).analyticAt univ_mem
  exact (analyticAt_const.add analyticAt_id.neg.cexp).div hP.neg (by change -dslope f 0 0≠0;rw [hd];norm_num)

theorem phaseUnit_ratio (s : ℂ) :
    phaseUnit s/s=(1+exp (-s))/(1-exp (-s)) := by
  have hd : s*dslope (fun w : ℂ=>exp (-w)) 0 s=exp (-s)-1 := by
    simpa only [sub_zero,smul_eq_mul,neg_zero,Complex.exp_zero] using
      sub_smul_dslope (fun w : ℂ=>exp (-w)) 0 s
  have h₁ : -dslope (fun w : ℂ=>exp (-w)) 0 s*s=1-exp (-s) := by
    linear_combination -hd
  rw [phaseUnit,div_div, h₁]

def dividedAngular {n : ℕ} (φ : ℝ) (B logB : ℂ→ℂ) (p : CollisionVariables n) : ℂ :=
  particleNormalization n (logB ((Real.cos φ:ℂ)+p.1))*
    (∏ i,(sinh (collisionGamma φ B i p))⁻¹)*
    ∏ e∈indexPairs n,
      (sineHalfDiv (p.2.1 e.1-p.2.1 e.2)/sinh ((collisionGamma φ B e.1 p+collisionGamma φ B e.2 p)/2))^2

def positiveAmplitude {n : ℕ} (φ : ℝ) (B logB : ℂ→ℂ) (p : CollisionVariables n) : ℂ :=
  (I*(Real.sin φ:ℂ))*phaseUnit (phaseIncrement φ B p)*dividedAngular φ B logB p

theorem positiveAmplitude_analytic {n : ℕ} {φ : ℝ} (h₀ : 0<φ) (hπ : φ<Real.pi) {B logB : ℂ→ℂ}
    (hB : AnalyticAt ℂ B (Real.cos φ:ℂ)) (hl : AnalyticAt ℂ logB (Real.cos φ:ℂ)) :
    AnalyticAt ℂ (positiveAmplitude (n:=n) φ B logB) 0 := by
  have hs : sinh ((φ:ℂ)*I)=I*(Real.sin φ:ℂ) := by rw [Complex.sinh_mul_I,←Complex.ofReal_sin,mul_comm]
  have hn : I*(Real.sin φ:ℂ)≠0 := mul_ne_zero I_ne_zero (ofReal_ne_zero.mpr (Real.sin_pos_of_pos_of_lt_pi h₀ hπ).ne')
  have g (i : Fin n) := gamma_analytic_center i h₀ hπ hB
  have g₀ (i : Fin n) := gamma_center i h₀ hπ B
  have z : AnalyticAt ℂ (fun p : CollisionVariables n=>(Real.cos φ:ℂ)+p.1) 0 := analyticAt_const.add analyticAt_fst
  have lg := hl.comp_of_eq z (by simp)
  have normA : AnalyticAt ℂ (fun p : CollisionVariables n=>particleNormalization n (logB ((Real.cos φ:ℂ)+p.1))) 0 :=
    ((analyticAt_const.mul lg).div_const).cexp.div_const
  have ones := Finset.analyticAt_fun_prod (c:= (0:CollisionVariables n)) Finset.univ
    (fun i _=>(Complex.analyticAt_sinh.comp (g i)).inv (by change sinh (collisionGamma φ B i 0)≠0;rw [g₀,hs];exact hn))
  have pairs (e : Fin n×Fin n) : AnalyticAt ℂ (fun p : CollisionVariables n=>
      (sineHalfDiv (p.2.1 e.1-p.2.1 e.2)/sinh ((collisionGamma φ B e.1 p+collisionGamma φ B e.2 p)/2))^2) 0 := by
    have hq := (sineHalfDiv_analytic _ (mem_univ _)).comp ((coordinate_analytic n e.1).sub (coordinate_analytic n e.2))
    have hd := Complex.analyticAt_sinh.comp (((g e.1).add (g e.2)).div_const (c:=(2:ℂ)))
    have huv : sinh ((collisionGamma φ B e.1 0+collisionGamma φ B e.2 0)/2)≠0 := by
      rw [g₀,g₀,show ((φ:ℂ)*I+(φ:ℂ)*I)/2=(φ:ℂ)*I by ring,hs]
      exact hn
    exact (hq.div hd huv).pow 2
  have hU := phaseUnit_analytic.comp_of_eq (phase_analytic_center (n:=n) h₀ hπ hB) (phase_center h₀ hπ B)
  exact (analyticAt_const.mul hU).mul ((normA.mul ones).mul (Finset.analyticAt_fun_prod _ (fun e _=>pairs e)))

end
end LinIsing.UISDC.Noncollinear

/- UISDCPositivePeriodInput -/

/-! The physical denominator satisfies the input Taylor estimate of A.4
on its actual complex zero-sum plane. The numerator includes the
original independent-angle Haar normalization and its phase. -/
namespace LinIsing.UISDC.Noncollinear
noncomputable section
open Set Metric Filter Complex Asymptotics Negative
open IsingBulk.AnisoF002.NegativeHT IsingBulk.AnisoF002.Isotropic BoundaryJets.Appendix
open scoped Topology BigOperators

theorem positiveDenominator_remainder (dim : ℕ) {φ : ℝ} (h₀ : 0<φ) (hπ : φ<Real.pi)
    {B : ℂ→ℂ} (hB : AnalyticAt ℂ B (Real.cos φ:ℂ)) :
    (fun p : CollisionVariables (dim+1)=>positiveDenominator φ B p-((dim+1:ℕ):ℂ)*p.1-
      (B (Real.cos φ:ℂ)/2)*planeCollisionQuadratic dim p.2)=O[𝓝 0] collisionRemainderWeight := by
  let n := dim+1
  let b : ℂ := Real.cos φ
  let s : ℂ := Real.sin φ
  let a := I*s
  let d := -I/s
  have hs : s≠0 := ofReal_ne_zero.mpr (Real.sin_pos_of_pos_of_lt_pi h₀ hπ).ne'
  have had : a*d=1 := by dsimp only [a,d];field_simp [hs];rw [I_sq];ring
  obtain ⟨K,hK,herr⟩ := positive_dispersion_taylor h₀ hπ hB
  have hper (i : Fin n) : ∀ᶠ p : CollisionVariables n in 𝓝 0,
      ‖collisionGamma φ B i p-(φ:ℂ)*I-d*(p.1+B b*(p.2.1 i)^2/2)‖≤
        K*(‖p.1‖^2+‖p.1‖*‖p.2.1 i‖^2+‖p.2.1 i‖^4) := by
    let f := fun p : CollisionVariables n=>(p.1,p.2.1 i)
    have hf : ContinuousAt f 0 :=
      continuous_fst.continuousAt.prodMk (coordinate_analytic n i).continuousAt
    have hlim : Tendsto f (𝓝 0) (𝓝 0) := by
      have he : f 0=0:=by ext <;> simp [f]
      have H:=hf.tendsto
      rwa [he] at H
    exact hlim.eventually herr
  apply IsBigO.of_bound (‖a‖*(n:ℝ)*K)
  filter_upwards [eventually_all.mpr hper,ball_mem_nhds (0:CollisionVariables n) zero_lt_one] with p hp hball
  have hnorm : ‖p‖≤1 := (show ‖p‖<1 by simpa only [mem_ball,dist_zero_right] using hball).le
  have hv : ‖p.2‖≤1 := (norm_snd_le p).trans hnorm
  let R := fun i : Fin n=>collisionGamma φ B i p-(φ:ℂ)*I-d*(p.1+B b*(p.2.1 i)^2/2)
  have hi (i : Fin n) : a*R i=a*collisionGamma φ B i p-a*((φ:ℂ)*I)-p.1-(B b/2)*(p.2.1 i)^2 := by
    dsimp only [R]
    linear_combination -(p.1+B b*(p.2.1 i)^2/2)*had
  have e : positiveDenominator φ B p-(n:ℂ)*p.1-(B b/2)*planeCollisionQuadratic dim p.2=
      a*∑ i,R i := by
    rw [Finset.mul_sum]
    simp_rw [hi]
    simp only [Finset.sum_sub_distrib,←Finset.mul_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul,positiveDenominator,phaseIncrement,planeCollisionQuadratic,a,s]
    ring
  have hq (i : Fin n) : ‖p.2.1 i‖≤‖p.2‖ := norm_le_pi_norm p.2.1 i
  have h4 : ‖p.2‖^4≤‖p.2‖^3 := by
    nlinarith only [mul_nonneg (pow_nonneg (norm_nonneg p.2) 3) (sub_nonneg.mpr hv)]
  have h2 : ‖p.2‖^2≤‖p.2‖ := by nlinarith only [mul_nonneg (norm_nonneg p.2) (sub_nonneg.mpr hv)]
  have hRi (i : Fin n) : ‖R i‖≤K*collisionRemainderWeight p := by
    apply (hp i).trans
    apply mul_le_mul_of_nonneg_left _ hK.le
    exact add_le_add (add_le_add_right (mul_le_mul_of_nonneg_left
      ((pow_le_pow_left₀ (norm_nonneg _) (hq i) 2).trans h2) (norm_nonneg _)) _) ((pow_le_pow_left₀ (norm_nonneg _) (hq i) 4).trans h4)
  change ‖positiveDenominator φ B p-(n:ℂ)*p.1-(B b/2)*planeCollisionQuadratic dim p.2‖≤_
  rw [e,norm_mul,Real.norm_eq_abs,abs_of_nonneg (show 0≤collisionRemainderWeight p by unfold collisionRemainderWeight;positivity)]
  calc
    _≤‖a‖*∑ i : Fin n,‖R i‖ := mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg a)
    _≤‖a‖*∑ _i : Fin n,K*collisionRemainderWeight p :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _=>hRi i) (norm_nonneg a)
    _=_ := by simp [mul_assoc]

theorem positive_center_raw (n : ℕ) {φ : ℝ} (h₀ : 0<φ) (hπ : φ<Real.pi) (B logB : ℂ→ℂ) :
    positiveAmplitude (n:=n) φ B logB 0=
      2*(I*(Real.sin φ:ℂ))*particleNormalization n (logB (Real.cos φ))/
        ((2:ℂ)^(2*n.choose 2)*(I*(Real.sin φ:ℂ))^(n^2)) := by
  let s := I*(Real.sin φ:ℂ)
  have g₀ (i : Fin n) := gamma_center i h₀ hπ B
  have hs : sinh ((φ:ℂ)*I)=s := by dsimp only [s];rw [sinh_mul_I,←ofReal_sin,mul_comm]
  have hhalf (z : ℂ) : (z+z)/2=z := by ring
  unfold positiveAmplitude dividedAngular
  simp only [phase_center h₀ hπ,phaseUnit_zero,g₀,hhalf,hs,Prod.fst_zero,add_zero,Prod.snd_zero,
    ZeroMemClass.coe_zero,Pi.zero_apply,sub_self,sineHalfDiv_zero,Finset.prod_const,Finset.card_univ,Fintype.card_fin,card_indexPairs]
  have hpow : ((1/2:ℂ)/s)^2=(1/2:ℂ)^2/s^2 := div_pow _ _ _
  rw [hpow]
  let a := particleNormalization n (logB (Real.cos φ))
  change s*2*(a*(s⁻¹)^n*(((1/2:ℂ)^2/s^2)^(n.choose 2)))=2*s*a/_
  calc
    _=2*s*a*((s⁻¹)^n*(((1/2:ℂ)^2/s^2)^(n.choose 2))) := by ring
    _=_ := by rw [hyperbolic_factors,twice_pairs_add];ring

/-- Both oriented quadratic coefficients lie in the same open half-plane
for every physical positive endpoint with Im B₀>0. -/
theorem positive_common_half_plane {n : ℕ} (hn : 0<n) {B₀ : ℂ} (hB : 0<B₀.im) :
    CommonHalfPlaneBeta.InCommonOpenHalfPlane ((n:ℂ)*I) (B₀/2) := by
  refine ⟨-I,?_,?_⟩
  · have e : (-I)*((n:ℂ)*I)=(n:ℂ) := by rw [show (-I)*((n:ℂ)*I)=-(n:ℂ)*I^2 by ring,I_sq];ring
    rw [e,natCast_re]
    exact_mod_cast hn
  · simp only [Complex.mul_re,Complex.neg_re,Complex.neg_im,Complex.I_re,Complex.I_im,
      Complex.div_ofNat_im,neg_zero,zero_mul,neg_one_mul,zero_sub,neg_neg]
    exact half_pos hB

end
end LinIsing.UISDC.Noncollinear

