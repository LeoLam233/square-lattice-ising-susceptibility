import IsingCommon.UISDCFrechetJets
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.SmoothSeries
import IsingCommon.UISDCManuscriptTransferCollar
import Mathlib.Analysis.Calculus.ParametricIntegral
import IsingCommon.ISOSiteMajorant
import IsingCommon.UISDCLocalInwardDisks
import IsingCommon.UISDCLocalOddKernel
import IsingCommon.UISDCLocalPhysicalJetSum
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-! The joint physical thermal and auxiliary jets of each particle and its true
parity tail, with uniform traces on the closed noncollinear collar. -/

/- UISDCParameterOnlyCauchy -/

/-! Cauchy estimates only in the auxiliary parameters after the thermal
derivatives have been estimated. The circle radius in this estimate is
independent of the transfer power. The order of differentiation is the
one in the actual collar contract. -/
namespace LinIsing.UISDC.Noncollinear
noncomputable section
open Set Filter Metric Complex
open scoped BigOperators Topology
variable {d : ℕ}

theorem coordinate_operator_expansion (L : ParameterPoint d→L[ℂ]ℂ) :
    L = L (1,0) • (ContinuousLinearMap.fst ℂ ℂ (Fin d→ℂ)) +
      ∑ i,L (parameterDirection i) •
        ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℂ ℂ (Fin d→ℂ))) := by
  classical
  apply ContinuousLinearMap.ext
  intro p
  have decomp : p=p.1 • ((1,0):ParameterPoint d)+∑ i,p.2 i • parameterDirection i := by
    apply Prod.ext
    · simp [parameterDirection, Prod.fst_sum]
    · funext j
      simp [parameterDirection, Prod.snd_sum, Finset.sum_apply, Pi.single_apply, apply_ite]
  calc
    L p = L (p.1 • ((1,0):ParameterPoint d)) + ∑ i,L (p.2 i • parameterDirection i) :=
      (congrArg L decomp).trans (by rw [map_add,map_sum])
    _ = _ := by
      simp only [map_smul, _root_.add_apply, _root_.sum_apply, _root_.smul_apply, smul_eq_mul]
      change p.1 * L (1,0) + ∑ i,p.2 i * L (parameterDirection i) =
        L (1,0) * p.1 + ∑ i,L (parameterDirection i) * p.2 i
      simp only [mul_comm]


theorem holomorphic_fderiv_on {f : ParameterPoint d→ℂ} {U : Set (ParameterPoint d)}
    (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) : DifferentiableOn ℂ (fderiv ℂ f) U := by
  classical
  let v : ParameterPoint d := (1,0)
  have hv : ‖v‖≤1 := by simp [v,Prod.norm_def]
  have h₀ := (holomorphic_partial hU hf hv).smul
    (differentiableOn_const (c:=ContinuousLinearMap.fst ℂ ℂ (Fin d→ℂ)))
  have h₁ (i : Fin d) := (holomorphic_partial hU hf (parameter_direction_norm i)).smul
    (differentiableOn_const (c:=(ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℂ ℂ (Fin d→ℂ))))
  apply (h₀.add (DifferentiableOn.fun_sum fun i _=>h₁ i)).congr
  intro x _
  exact coordinate_operator_expansion (fderiv ℂ f x)

theorem holomorphic_direction_swap {f : ParameterPoint d→ℂ} {U : Set (ParameterPoint d)}
    (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) {p : ParameterPoint d} (hp : p∈U)
    (u v : ParameterPoint d) :
    fderiv ℂ (fun x=>fderiv ℂ f x v) p u=fderiv ℂ (fun x=>fderiv ℂ f x u) p v := by
  have H := (holomorphic_fderiv_on hU hf).differentiableAt (hU.mem_nhds hp)
  have he (a : ParameterPoint d) : fderiv ℂ (fun x=>fderiv ℂ f x a) p =
      (ContinuousLinearMap.apply ℂ ℂ a).comp (fderiv ℂ (fderiv ℂ f) p) :=
    ((ContinuousLinearMap.apply ℂ ℂ a).hasFDerivAt.comp p H.hasFDerivAt).fderiv
  rw [he v,he u]
  have hevent : ∀ᶠ y in 𝓝 p, HasFDerivAt f (fderiv ℂ f y) y := by
    filter_upwards [hU.mem_nhds hp] with y hy
    exact (hf.differentiableAt (hU.mem_nhds hy)).hasFDerivAt
  exact second_derivative_symmetric_of_eventually (f:=f) hevent H.hasFDerivAt u v

theorem directional_permutation {f : ParameterPoint d→ℂ} {U : Set (ParameterPoint d)}
    (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) {I J : List (ParameterPoint d)} (hIJ : I.Perm J)
    (hI : ∀ v∈I,‖v‖≤1) : EqOn (directionalJets I f) (directionalJets J f) U := by
  induction hIJ with
  | nil => exact fun _ _=>rfl
  | @cons v l₁ l₂ e ih =>
    have he := ih (fun w hw=>hI w (List.mem_cons_of_mem v hw))
    intro x hx
    have near : directionalJets l₁ f =ᶠ[𝓝 x] directionalJets l₂ f := by
      filter_upwards [hU.mem_nhds hx] with y hy
      exact he hy
    exact congrArg (fun L : ParameterPoint d→L[ℂ]ℂ=>L v) near.fderiv_eq
  | swap v w I =>
    have hin : ∀ a∈I,‖a‖≤1 :=
      fun a ha=>hI a (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ha))
    exact fun x hx=>holomorphic_direction_swap hU (jets_holomorphic hU hf I hin) hx _ _
  | trans h₁ h₂ ih₁ ih₂ =>
    exact (ih₁ hI).trans (ih₂ (fun a ha=>hI a (h₁.mem_iff.mpr ha)))

theorem directional_append {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (I J : List X) (f : X→ℂ) :
    directionalJets (I++J) f=directionalJets I (directionalJets J f) := by
  induction I with
  | nil => rfl
  | cons a I ih => simp only [List.cons_append,directionalJets,ih]

theorem auxiliary_cauchy_after_thermal {f : ParameterPoint d→ℂ} {U : Set (ParameterPoint d)}
    (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) (I : List (Fin d)) (j : ℕ)
    {h : ℂ} {η : Fin d→ℂ} {r M : ℝ} (hr : 0<r)
    (hsub : ∀ η'∈closedBall η r,(h,η')∈U)
    (hbound : ∀ η'∈closedBall η r,‖iteratedDeriv j (fun z=>f (z,η')) h‖≤M) :
    ‖Collar.mixedDerivative I j (fun z η'=>f (z,η')) h η‖≤cauchyCost I.length r*M := by
  let t : ParameterPoint d := (1,0)
  let T := List.replicate j t
  let P := I.map parameterDirection
  let g := directionalJets T f
  let E := fun p : ParameterPoint d=>(h,p.2)
  have hT : ∀ v∈T,‖v‖≤1 := by
    intro v hv
    obtain rfl := List.eq_of_mem_replicate hv
    simp [t,Prod.norm_def]
  have hP := parameter_list_norm I
  have hg : DifferentiableOn ℂ g U := jets_holomorphic hU hf T hT
  have hEU := hU.preimage (continuous_const.prodMk continuous_snd : Continuous E)
  have hE : DifferentiableOn ℂ (g ∘ E) (E⁻¹'U) := hg.comp
    ((differentiableOn_const h).prodMk differentiableOn_snd) (fun _ hx=>hx)
  have hball : closedBall (h,η) r⊆E⁻¹'U := by
    intro x hx
    exact hsub _ ((le_max_right _ _).trans (show max (dist x.1 h) (dist x.2 η)≤r from mem_closedBall.mp hx))
  have point := hsub η (mem_closedBall_self hr.le)
  have hel (p : ParameterPoint d) (hp : p∈U) :
      g p=iteratedDeriv j (fun z=>f (z,p.2)) p.1 := by
    simpa only [g,T,t,mixedDirections,List.map_nil,List.append_nil,Collar.mixedDerivative,Collar.parameterDerivative]
      using mixed_jet_holomorphic hU hf hp [] j
  have e : directionalJets P g (h,η)=directionalJets P (g∘E) (h,η) :=
    (parameter_jet_holomorphic hU hg point I).trans (parameter_jet_holomorphic hEU hE point I).symm
  have hb (p) (hp : p∈closedBall (h,η) r) : ‖(g∘E) p‖≤M := by
    have hη : p.2∈closedBall η r := (le_max_right _ _).trans (mem_closedBall.mp hp)
    exact (congrArg norm (hel (E p) (hsub _ hη))).le.trans (hbound _ hη)
  have estimate := directional_cauchy_holomorphic hEU hE P hP hr hball hb
  have perm : (T++P).Perm (P++T) := List.perm_append_comm
  have eq := directional_permutation hU hf perm (mixed_direction_norm j I) point
  rw [←mixed_jet_holomorphic hU hf point I j]
  change ‖directionalJets (T++P) f (h,η)‖≤_
  rw [eq,directional_append,e]
  simpa only [P,List.length_map] using estimate

end
end LinIsing.UISDC.Noncollinear

/- UISDCParameterNormalLimits -/

/-! Inside the open side, any coordinate derivative of a normally
convergent family is obtained from the same family term by term. The
uniform bound is needed on a ball about the point, before restricting to
the smaller disk on which the derivative is taken. -/
namespace LinIsing.UISDC.Noncollinear
noncomputable section
open Set Filter Metric
open scoped Topology BigOperators

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [FiniteDimensional ℂ X]
variable {ι : Type*}

def locallyMajorized (U : Set X) (f : ι→X→ℂ) : Prop :=
  ∀ x∈U,∃ r>0,closedBall x r⊆U ∧ ∃ M : ι→ℝ,Summable M ∧
    ∀ i,∀ w∈closedBall x r,‖f i w‖≤M i

theorem locally_majorized_jets {U : Set X} {f : ι→X→ℂ}
    (ho : IsOpen U) (hf : ∀ i,DifferentiableOn ℂ (f i) U) (hm : locallyMajorized U f)
    (I : List X) (hI : ∀ v∈I,‖v‖≤1) :
    locallyMajorized U (fun i=>directionalJets I (f i)) := by
  intro x hx
  obtain ⟨r,hr,hU,M,hM,hb⟩:=hm x hx
  let s:=r/2
  have hs : 0<s := half_pos hr
  refine ⟨s,hs,(closedBall_subset_closedBall (half_le_self hr.le)).trans hU,
    fun i=>cauchyCost I.length s*M i,hM.mul_left _,?_⟩
  intro i w hw
  have h : closedBall w s⊆closedBall x r := closedBall_subset_closedBall'
    (by dsimp only [s] at hw ⊢; linarith only [mem_closedBall.mp hw])
  exact directional_cauchy_holomorphic ho (hf i) I hI hs (h.trans hU) (fun z hz=>hb i z (h hz))

omit [FiniteDimensional ℂ X] in
theorem normal_series_fderiv {U : Set X} {f : ι→X→ℂ}
    (ho : IsOpen U) (hf : ∀ i,DifferentiableOn ℂ (f i) U) (hm : locallyMajorized U f)
    {x : X} (hx : x∈U) :
    DifferentiableAt ℂ (fun z=>∑' i,f i z) x ∧
      HasSum (fun i=>fderiv ℂ (f i) x) (fderiv ℂ (fun z=>∑' i,f i z) x) := by
  obtain ⟨r,hr,hU,M,hM,hb⟩:=hm x hx
  let s:=r/2
  have hs : 0<s := half_pos hr
  have sub : ball x s⊆closedBall x r :=
    (ball_subset_ball (half_le_self hr.le)).trans ball_subset_closedBall
  have huv {w} (hw : w∈ball x s) : closedBall w s⊆closedBall x r :=
    closedBall_subset_closedBall' (by dsimp only [s] at hw ⊢; linarith only [mem_ball.mp hw])
  have bd (i) (w) (hw : w∈ball x s) : ‖fderiv ℂ (f i) w‖≤s⁻¹*M i := by
    have h:=norm_fderiv_cauchy hs (fun z hz=>(hf i).differentiableAt (ho.mem_nhds (hU (huv hw hz))))
      (fun z hz=>hb i z (huv hw hz))
    simpa only [div_eq_mul_inv,mul_comm (M i)] using h
  have hu:=hM.mul_left s⁻¹
  have hsum:=hasFDerivAt_tsum_of_isPreconnected hu isOpen_ball (convex_ball x s).isPreconnected
    (fun i w hw=>((hf i).differentiableAt (ho.mem_nhds (hU (sub hw)))).hasFDerivAt) bd
    (mem_ball_self hs) (hM.of_norm_bounded (fun i=>hb i x (mem_closedBall_self hr.le))) (mem_ball_self hs)
  refine ⟨hsum.differentiableAt,?_⟩
  rw [hsum.fderiv]
  exact (hu.of_norm_bounded (fun i=>bd i x (mem_ball_self hs))).hasSum

theorem normal_directional_series {U : Set X} {f : ι→X→ℂ}
    (ho : IsOpen U) (hf : ∀ i,DifferentiableOn ℂ (f i) U) (hm : locallyMajorized U f)
    (I : List X) (hI : ∀ v∈I,‖v‖≤1) :
    ∀ x∈U,HasSum (fun i=>directionalJets I (f i) x)
      (directionalJets I (fun z=>∑' i,f i z) x) := by
  induction I with
  | nil =>
    intro x hx
    obtain ⟨r,hr,_,M,hM,hb⟩:=hm x hx
    exact (hM.of_norm_bounded (fun i=>hb i x (mem_closedBall_self hr.le))).hasSum
  | cons v I ih =>
    have hI' : ∀ w∈I,‖w‖≤1 := fun w hw=>hI w (List.mem_cons_of_mem v hw)
    let g := fun i=>directionalJets I (f i)
    intro x hx
    have hd := (normal_series_fderiv ho (fun i=>jets_holomorphic ho (hf i) I hI')
      (locally_majorized_jets ho hf hm I hI') hx).2
    have eq : (fun z=>∑' i,g i z) =ᶠ[𝓝 x] directionalJets I (fun z=>∑' i,f i z) := by
      filter_upwards [ho.mem_nhds hx] with z hz
      exact (ih hI' z hz).tsum_eq
    have h := ((ContinuousLinearMap.apply ℂ ℂ v)).hasSum hd
    change HasSum (fun i=>fderiv ℂ (g i) x v) (fderiv ℂ (directionalJets I (fun z=>∑' i,f i z)) x v)
    rw [←eq.fderiv_eq]
    exact h

theorem normal_mixed_series {d : ℕ} {U : Set (ParameterPoint d)} {f : ι→ParameterPoint d→ℂ}
    (ho : IsOpen U) (hf : ∀ i,DifferentiableOn ℂ (f i) U) (hm : locallyMajorized U f)
    (I : List (Fin d)) (j : ℕ) {x : ParameterPoint d} (hx : x∈U) :
    HasSum (fun i=>Collar.mixedDerivative I j (fun z η=>f i (z,η)) x.1 x.2)
      (Collar.mixedDerivative I j (fun z η=>∑' i,f i (z,η)) x.1 x.2) := by
  have hd : DifferentiableOn ℂ (fun z=>∑' i,f i z) U :=
    fun z hz=>(normal_series_fderiv ho hf hm hz).1.differentiableWithinAt
  simpa only [mixed_jet_holomorphic ho hd hx I j,mixed_jet_holomorphic ho (hf _) hx I j]
    using normal_directional_series ho hf hm (mixedDirections j I) (mixed_direction_norm j I) x hx

end
end LinIsing.UISDC.Noncollinear

/- UISDCParametersUnderHaar -/

/-! Joint complex differentiation of a fixed Haar integral. The angular
map may include the unwrapped dependent last angle. Only the actual
image of the integration cube is required to lie in the regular locus. -/
namespace LinIsing.UISDC.Noncollinear
noncomputable section
open Set Metric Filter MeasureTheory
open scoped Topology

theorem parameters_under_haar {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [CompleteSpace X] [ProperSpace X] {n d : ℕ} {T : Set (Fin n→ℝ)} (hT : IsCompact T)
    {J : (Fin n→ℝ)→(Fin d→ℂ)} (hJ : Continuous J) (G : X × (Fin d→ℂ)→ℂ)
    {x : X} (ha : ∀ a∈T,AnalyticAt ℂ G (x,J a)) :
    DifferentiableAt ℂ (fun p=>∫ a in T,G (p,J a)) x := by
  let u := fun t : X×(Fin n→ℝ)=>(t.1,J t.2)
  have hu : Continuous u := continuous_fst.prodMk (hJ.comp continuous_snd)
  let O := u ⁻¹' {p | AnalyticAt ℂ G p}
  have hO : IsOpen O := (isOpen_analyticAt ℂ G).preimage hu
  have sub : ({x}:Set X)×ˢT⊆O := by
    rintro ⟨z,a⟩ ⟨ht,ha'⟩
    obtain rfl := mem_singleton_iff.mp ht
    exact ha a ha'
  obtain ⟨V,W,hV,_,hx,hTW,hin⟩ := generalized_tube_lemma (isCompact_singleton (x:=x)) hT hO sub
  have hreg {p : X} (hp : p∈V) {a : Fin n→ℝ} (ha' : a∈T) :
      AnalyticAt ℂ G (p,J a) := hin (show (p,a)∈V×ˢW from ⟨hp,hTW ha'⟩)
  let F := fun (p : X) (a : Fin n→ℝ)=>G (p,J a)
  let D := fun (p : X) (a : Fin n→ℝ)=>(fderiv ℂ G (p,J a)).comp
    (ContinuousLinearMap.inl ℂ X (Fin d→ℂ))
  have hf {p : X} (hp : p∈V) : ContinuousOn (F p) T :=
    fun a ha'=>((hreg hp ha').continuousAt.comp (f:=fun y : Fin n→ℝ=>(p,J y))
      (continuous_const.prodMk hJ).continuousAt).continuousWithinAt
  have hd (t : X×(Fin n→ℝ)) (hp : t.1∈V) (ha' : t.2∈T) :
      ContinuousAt (fun t : X×(Fin n→ℝ)=>D t.1 t.2) t :=
    (((hreg hp ha').fderiv.continuousAt).comp (f:=u) hu.continuousAt).clm_comp continuousAt_const
  obtain ⟨r,hr,hrV⟩ := Metric.mem_nhds_iff.mp (hV.mem_nhds (hx (mem_singleton x)))
  let K := closedBall x (r/2)
  have hK : K⊆V := (closedBall_subset_ball (half_lt_self hr)).trans hrV
  have hKn : K∈𝓝 x := closedBall_mem_nhds _ (half_pos hr)
  have hv : x∈V := hx (mem_singleton x)
  obtain ⟨M,hM⟩ := ((isCompact_closedBall x (r/2)).prod hT).exists_bound_of_continuousOn
    (f:=fun t : X×(Fin n→ℝ)=>D t.1 t.2) (fun t ht=>(hd t (hK ht.1) ht.2).continuousWithinAt)
  have hm : ∀ᶠ p in 𝓝 x,AEStronglyMeasurable (F p) (volume.restrict T) :=
    Filter.eventually_of_mem (hV.mem_nhds hv) fun p hp=>(hf hp).aestronglyMeasurable hT.measurableSet
  have hdx : ContinuousOn (D x) T := fun a ha'=>
    ((hd (x,a) hv ha').comp (f:=fun y : Fin n→ℝ=>(x,y))
      (continuous_const.prodMk continuous_id).continuousAt).continuousWithinAt
  have hbound : ∀ᵐ a ∂volume.restrict T,∀ p∈K,‖D p a‖≤M := by
    filter_upwards [ae_restrict_mem (μ:=volume) hT.measurableSet] with a ha'
    exact fun p hp=>hM (p,a) ⟨hp,ha'⟩
  have hdiff : ∀ᵐ a ∂volume.restrict T,∀ p∈K,HasFDerivAt (fun z=>F z a) (D p a) p := by
    filter_upwards [ae_restrict_mem (μ:=volume) hT.measurableSet] with a ha'
    exact fun p hp=>(hreg (hK hp) ha').differentiableAt.hasFDerivAt.comp p
      (hasFDerivAt_prodMk_left (𝕜:=ℂ) p (J a))
  exact (hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜:=ℂ) (μ:=volume.restrict T)
    (F:=F) (F':=D) (bound:=fun _=>M) hKn hm ((hf hv).integrableOn_compact hT)
    (hdx.aestronglyMeasurable hT.measurableSet) hbound (integrableOn_const hT.measure_ne_top) hdiff).differentiableAt

end
end LinIsing.UISDC.Noncollinear

/- UISDCJointPowerIntegral -/

/-! Each thermal transfer term, including L=0, is jointly holomorphic in
the temperature and every auxiliary variable in one collar neighborhood.
Holomorphy first holds in the two independent raw coordinates (z,B), before
composition with a physical chart. The integrals keep the original N−1 angles. -/
namespace LinIsing.UISDC.Noncollinear
noncomputable section
open Set Filter Metric MeasureTheory Complex Negative BoundaryJets.Tails
open scoped Topology BigOperators

def rawPowerDensity (n : ℕ) (neg : Bool) (s : ℤ) (L : ℕ)
    (v : (ℂ × ℂ)×(Fin n→ℂ)) : ℂ :=
  (∏ i,rho neg v.1.1 v.1.2 (v.2 i))^L*retainedZeros n 0 v.2*
    filledNumerator n 0 neg v.1.1 v.1.2 (chosenLog s v.1.2) v.2

theorem raw_power_analytic (n : ℕ) (neg : Bool) (s : ℤ) (L : ℕ)
    (p : ℂ × ℂ) (q : Fin n→ℂ) (hB : p.2∈slitPlane)
    (hg : ∀ i,AnalyticAt ℂ arcoshLift (W neg p.1 p.2 (q i)))
    (hd : ∀ i j,1-rho neg p.1 p.2 (q i)*rho neg p.1 p.2 (q j)≠0) :
    AnalyticAt ℂ (rawPowerDensity n neg s L) (p,q) := by
  let X := (ℂ × ℂ)×(Fin n→ℂ)
  have hh : AnalyticAt ℂ (fun x : X=>x.1.1) (p,q) := analyticAt_fst.comp analyticAt_fst
  have hC : AnalyticAt ℂ (fun x : X=>x.1.2) (p,q) := analyticAt_snd.comp analyticAt_fst
  have hl : AnalyticAt ℂ (fun x : X=>chosenLog s x.1.2) (p,q) := (hC.clog hB).add analyticAt_const
  have hq (i : Fin n) : AnalyticAt ℂ (fun x : X=>x.2 i) (p,q) :=
    ((ContinuousLinearMap.proj i : (Fin n→ℂ) →L[ℂ] ℂ).comp
      (ContinuousLinearMap.snd ℂ (ℂ × ℂ) (Fin n→ℂ))).analyticAt _
  have hu (i : Fin n) : AnalyticAt ℂ (fun x : X=>rho neg x.1.1 x.1.2 (x.2 i)) (p,q) :=
    (upperRoot_analytic_of_germ (hg i)).comp_of_eq
      (hh.add (hC.mul (analyticAt_const.sub (Complex.analyticAt_cos.comp (hq i))))) rfl
  exact ((((Finset.analyticAt_fun_prod Finset.univ (fun i _=>hu i)).pow L).mul
    (retained_analytic n 0 hq)).mul (filled_analytic n 0 neg hh hC hl hq hg hd))

def extendedPower (m : ℕ) (neg : Bool) (s : ℤ) (L : ℕ) (v : ℂ × ℂ) : ℂ :=
  (((m+1).factorial:ℂ)*(2*(Real.pi:ℂ))^m)⁻¹*
    ∫ x in ISO.angularCube m,rawPowerDensity (m+1) neg s L (v,realSection m x)

theorem raw_power_is_physical (m : ℕ) (neg : Bool) (s : ℤ) (L : ℕ) {p : ℂ × ℂ}
    (hs : p.2∈slitPlane) (hd : ∀ a b : ℝ,1-rho neg p.1 p.2 a*rho neg p.1 p.2 b≠0) :
    extendedPower m neg s L p=physicalPower m neg p.1 p.2 (chosenLog s p.2) L := by
  unfold extendedPower physicalPower
  rw [setIntegral_congr_set (angular_cube_ae m)]
  congr 1
  apply setIntegral_congr_fun (ISO.cube_compact m).measurableSet
  intro x _
  let q:=realSection m x
  have fac := numerator_factorization (m+1) 0 neg p.1 p.2 _ (exp_chosenLog s (slitPlane_ne_zero hs))
    q (fun i j=>hd (Angular.constrainedAngles 0 x i) (Angular.constrainedAngles 0 x j))
  have eq (i : Fin (m+1)) : exp (-gamma neg p.1 p.2 (q i))=rho neg p.1 p.2 (q i) := exp_neg_arcoshLift _
  change (∏ i,rho neg p.1 p.2 (q i))^L*retainedZeros (m+1) 0 q*
    filledNumerator (m+1) 0 neg p.1 p.2 (chosenLog s p.2) q =
    (∏ i,exp (-gamma neg p.1 p.2 (q i)))^L*numerator neg p.1 p.2 (chosenLog s p.2) q
  simp_rw [eq,fac,mul_assoc]

def familyPower {d : ℕ} (F : Collar.Family d) (m L : ℕ) (p : ParameterPoint d) : ℂ :=
  extendedPower m F.negativeEndpoint F.logSheet L (p.1,F.chart p.1 p.2)

theorem joint_physical_powers {d : ℕ} (F : Collar.Family d) (hF : Collar.Admissible F) :
    ∃ U : Set (ParameterPoint d),IsOpen U ∧ familyBase F⊆U ∧
      ∃ κ>0,∃ C>0,∀ m L : ℕ, DifferentiableOn ℂ (familyPower F m L) U ∧
      (∀ p∈U,familyPower F m L p=
        physicalPower m F.negativeEndpoint p.1 (F.chart p.1 p.2) (chosenLog F.logSheet (F.chart p.1 p.2)) L) ∧
      ∀ p∈U,‖familyPower F m 0 p‖≤C^(m+1)/((m+1).factorial:ℝ)*Real.exp (-κ*((m+1:ℕ):ℝ)^2) := by
  obtain ⟨U,hU,hbase,β,_,M,_,κ,hκ,hB,hg,hd,hn⟩:=physical_transfer_family F hF
  obtain ⟨C,hC,hN⟩:=hn 1
  refine ⟨U,hU,hbase,κ,hκ,C,hC,?_⟩
  intro m L
  have real_id (s : ℕ) {p : ParameterPoint d} (hp : p∈U) :=
    raw_power_is_physical m F.negativeEndpoint F.logSheet s (p:=(p.1,F.chart p.1 p.2))
      (hB p hp).2.1 (hd p hp)
  refine ⟨?_,fun p hp=>real_id L hp,?_⟩
  · intro p hp
    let neg:=F.negativeEndpoint
    let G:=rawPowerDensity (m+1) neg F.logSheet L
    let P:=fun t : ParameterPoint d=>(t.1,F.chart t.1 t.2)
    have diff := parameters_under_haar (X:=ℂ × ℂ) (x:=P p) (ISO.cube_compact m)
      (real_section_continuous m) G (fun x _=>raw_power_analytic _ neg F.logSheet L _ _
        (hB p hp).2.1 (fun i=>(hg p hp (Angular.constrainedAngles 0 x i)).1)
        (fun i j=>hd p hp (Angular.constrainedAngles 0 x i) (Angular.constrainedAngles 0 x j)))
    have hP : DifferentiableAt ℂ P p := differentiableAt_fst.prodMk (hB p hp).1
    exact ((differentiableAt_const _).mul (diff.comp p hP)).differentiableWithinAt
  · intro p hp
    let neg:=F.negativeEndpoint
    let B:=F.chart p.1 p.2
    let logB:=chosenLog F.logSheet B
    let Q := ISO.angularCube m
    let H := fun x : Fin m→ℝ=>numerator neg p.1 B logB (realSection m x)
    let K:=C^(m+1)*Real.exp (-κ*((m+1:ℕ):ℝ)^2)
    have hH (x : Fin m→ℝ) : ‖H x‖≤K := by
      let q := Angular.constrainedAngles (d:=m) 0 x
      let e : 1+m=m+1 := Nat.add_comm _ _
      let a := fun i : Fin (1+m)=>q (finCongr e i)
      have eq := numerator_factorization 1 m neg p.1 B logB (exp_chosenLog _ (slitPlane_ne_zero (hB p hp).2.1))
        (fun i=>(a i:ℂ)) (fun i j=>hd p hp (a i) (a j))
      have one : retainedZeros 1 m (fun i=>(a i:ℂ))=1 := by simp [retainedZeros,ManuscriptCauchy.unordered]
      rw [one,one_mul] at eq
      have bd := hN m p hp a
      rw [←eq] at bd
      change ‖numerator neg p.1 B logB (fun i=>(q i:ℂ))‖≤K
      rw [←numerator_cast e neg p.1 B logB (fun i=>(q i:ℂ))]
      simpa only [a,e] using bd
    have integ := norm_setIntegral_le_of_norm_le_const (μ:=volume) (f:=H)
      (ISO.cube_compact m).measure_lt_top fun x _=>hH x
    unfold familyPower
    rw [real_id 0 hp]
    simp only [physicalPower,pow_zero,one_mul,setIntegral_congr_set (angular_cube_ae m)]
    change ‖(((m+1).factorial:ℂ)*(2*(Real.pi:ℂ))^m)⁻¹*(∫ x in Q,H x)‖≤_
    have scale : ‖(((m+1).factorial:ℂ)*(2*(Real.pi:ℂ))^m)⁻¹‖=
        (((m+1).factorial:ℝ)*(2*Real.pi)^m)⁻¹ := by
      simp [norm_pow,Complex.norm_real,abs_of_nonneg Real.pi_nonneg]
    rw [norm_mul,scale]
    change ‖∫ x in ISO.angularCube m,H x‖≤_ at integ
    rw [ISO.angle_cube_real_volume] at integ
    apply (mul_le_mul_of_nonneg_left integ (by positivity)).trans_eq
    have hfac : ((m+1).factorial:ℝ)≠0 := by exact_mod_cast Nat.factorial_ne_zero _
    dsimp only [K]
    field_simp [hfac,Real.pi_ne_zero]

end
end LinIsing.UISDC.Noncollinear

/- UISDCNoncollinearMixedPowers -/

/-! Mixed collar estimates. The thermal derivatives retain exactly the
power of L from the affine Gaussian integral. Auxiliary derivatives are
then taken on disks of fixed radius inside the larger parameter set. -/
namespace LinIsing.UISDC.Noncollinear
noncomputable section
open Set Filter Metric Complex BoundaryJets.Tails Negative
open scoped Topology BigOperators

abbrev fullPowerJet {d : ℕ} (F : Collar.Family d) (m L : ℕ) (I : List (Fin d)) (j : ℕ)
    (p : ParameterPoint d) : ℂ :=
  Collar.mixedDerivative I j (fun h η=>familyPower F m L (h,η)) p.1 p.2

def powerWeight (D κ : ℝ) (N : ℕ) : ℝ :=
  D^N/(N.factorial:ℝ)*Real.exp (-κ*(N:ℝ)^2)

def powerRate (c : ℝ) (m r L j : ℕ) (q₀ : ℝ) (z : ℂ) : ℝ :=
  (L:ℝ)^((j:ℝ)-transferExponent (m+r) (m+1))*
    Real.exp (-(c/2)*L*(((m+r+1:ℕ):ℝ)*z.im+
      (Winding.windingDistance (-((m+r+1:ℕ):ℝ)*q₀))^2/((m+r+1:ℕ):ℝ)))

theorem unmasked_family_power_germ {d : ℕ} (F : Collar.Family d) (hF : Collar.Admissible F) :
    ∃ U : Set (ParameterPoint d),IsOpen U ∧ familyBase F⊆U ∧
    ∃ κ>0,∃ C>0,(∀ m L : ℕ,DifferentiableOn ℂ (familyPower F m L) U) ∧
    (∀ m : ℕ,∀ p∈U,‖familyPower F m 0 p‖≤powerWeight C κ (m+1)) ∧
    ∀ m r L : ℕ,∀ p∈U,
      familyPower F (m+r) L p=chartPower F p.2 m r L (fun _=>true) p.1 := by
  obtain ⟨V,hV,hv,κ,hκ,C,hC,hs⟩:=joint_physical_powers F hF
  obtain ⟨W,hW,hw,_,_,_,_,_,_,hb,hg,hd,_⟩:=physical_transfer_family F hF
  refine ⟨V∩W,hV.inter hW,fun p hp=>⟨hv hp,hw hp⟩,κ,hκ,C,hC,
    fun m L=>(hs m L).1.mono inter_subset_left,
    fun m p hp=>(hs m 0).2.2 p hp.1,?_⟩
  intro m r L p hp
  rw [(hs (m+r) L).2.1 p hp.1]
  symm
  exact power_identity_on_regular_sheet F p.2 m r L (fun _=>true) (hb p hp.2).2.1
    (fun x=>(hg p hp.2 x).1) (hd p hp.2)

theorem collar_mixed_physical_powers {d : ℕ} (F : Collar.Family d) (hF : Collar.Admissible F)
    {K : Set (Fin d→ℂ)} (hK : IsCompact K) (hKP : K⊆Collar.parameterSet F) :
    ∃ U : Set (ParameterPoint d),IsOpen U ∧ familyBase F⊆U ∧
    ∃ y>0,∃ c>0,∃ κ>0,∃ ρ>0,∀ m : ℕ,1≤m → ∀ j : ℕ,∃ D>0,
      (∀ r L : ℕ,DifferentiableOn ℂ (familyPower F (m+r) L) U) ∧
      (∀ p∈Collar.strip F.a F.b y ×ˢ K,closedBall p ρ⊆U) ∧
      ∀ I : List (Fin d),∀ r : ℕ,
        (∀ p∈Collar.strip F.a F.b y ×ˢ K,‖fullPowerJet F (m+r) 0 I j p‖≤
          cauchyCost (mixedDirections j I).length ρ*powerWeight D κ (m+r+1)) ∧
        ∀ L : ℕ,1≤L → ∀ p∈Collar.strip F.a F.b y ×ˢ K,‖fullPowerJet F (m+r) L I j p‖≤
          cauchyCost I.length ρ*powerWeight D κ (m+r+1)*
            powerRate c m r L j (baseAngle F.negativeEndpoint) p.1 := by
  obtain ⟨U,hU,hsub,κ₀,hκ₀,C,hC,hregular,hzero,he⟩:=unmasked_family_power_germ F hF
  obtain ⟨y₁,hy₁,_,c,hc,κ₁,hκ₁,hest⟩:=physical_power_budget F hF
  obtain ⟨y₂,hy₂,_,hrect⟩:=common_thermal_rectangle hF hU hsub
  have hP : IsOpen (Collar.parameterSet F) := isOpen_set_pi finite_univ (fun _ _=>isOpen_ball)
  obtain ⟨s,hs,hsP⟩:=hK.exists_cthickening_subset_open hP hKP
  let ρ:=min s y₂
  let y:=min y₁ y₂
  let κ:=min κ₀ κ₁
  have hρ : 0<ρ := lt_min hs hy₂
  have hκ : 0<κ := lt_min hκ₀ hκ₁
  have cover {u w : ℝ} (hu : 0≤u) (huv : u≤w) :
      Collar.strip F.a F.b u⊆Transfer.closedRectangle (F.a-w) (F.b+w) w :=
    fun z hz=>⟨⟨by linarith only [hu,huv,hz.1.1],by linarith only [hu,huv,hz.1.2]⟩,hz.2.1,hz.2.2.trans huv⟩
  have hy : 0<y := lt_min hy₁ hy₂
  have hη {η η' : Fin d→ℂ} (hη : η∈K) (hη' : η'∈closedBall η ρ) : η'∈Collar.parameterSet F :=
    hsP (closedBall_subset_cthickening hη s ((closedBall_subset_closedBall (min_le_left s y₂)) hη'))
  have hball {p : ParameterPoint d} (hp : p∈Collar.strip F.a F.b y×ˢK) : closedBall p ρ⊆U := by
    rintro ⟨z,η⟩ h
    have hb:=mem_closedBall.mp h
    rw [Prod.dist_eq] at hb
    have hd:=(max_le_iff.mp hb)
    exact hrect η (subset_closure (hη hp.2 (mem_closedBall.mpr hd.2))) p.1
      (cover hy.le (min_le_right _ _) hp.1) z (mem_closedBall.mpr (hd.1.trans (min_le_right _ _)))
  have weight_mono {a b k t : ℝ} (ha : 0≤a) (hab : a≤b) (hkt : k≤t) (N : ℕ) :
      powerWeight a t N≤powerWeight b k N := by
    unfold powerWeight
    apply mul_le_mul (div_le_div_of_nonneg_right (pow_le_pow_left₀ ha hab _) (by positivity))
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hkt) (sq_nonneg _)))
      (Real.exp_pos _).le (div_nonneg (pow_nonneg (ha.trans hab) _) (Nat.cast_nonneg _))
  refine ⟨U,hU,hsub,y,hy,c,hc,κ,hκ,ρ,hρ,?_⟩
  intro m hm j
  obtain ⟨D,hD,hh⟩:=hest m hm j
  let A:=max C D
  refine ⟨A,hC.trans_le (le_max_left _ _),fun r L=>hregular (m+r) L,fun p hp=>hball hp,?_⟩
  intro I r
  constructor
  · intro p hp
    apply mixed_cauchy_holomorphic hU (hregular (m+r) 0) I j hρ (hball hp)
    intro w hw
    exact (hzero (m+r) w (hball hp hw)).trans (weight_mono hC.le (le_max_left _ _) (min_le_left _ _) _)
  · intro L hL p hp
    have subη (e) (he' : e∈closedBall p.2 ρ) : (p.1,e)∈U := by
      apply hball hp
      rw [mem_closedBall,Prod.dist_eq,dist_self,max_eq_right (dist_nonneg : 0≤dist e p.2)]
      exact mem_closedBall.mp he'
    have bd (e) (he' : e∈closedBall p.2 ρ) :
        ‖iteratedDeriv j (fun z=>familyPower F (m+r) L (z,e)) p.1‖≤
          powerWeight A κ (m+r+1)*powerRate c m r L j (baseAngle F.negativeEndpoint) p.1 := by
      have E : (fun z=>familyPower F (m+r) L (z,e)) =ᶠ[𝓝 p.1] chartPower F e m r L (fun _=>true) := by
        have near : ∀ᶠ t : ℂ in 𝓝 p.1,(t,e)∈U := (continuous_id.prodMk
          (continuous_const (y:=e))).continuousAt.preimage_mem_nhds (hU.mem_nhds (subη e he'))
        exact near.mono (fun z hz=>he m r L (z,e) hz)
      rw [E.iteratedDeriv_eq]
      have H:=(hh e (subset_closure (hη hp.2 he')) (fun _=>true) r L hL p.1
        (cover hy.le (min_le_left _ _) hp.1)).2.1
      exact H.trans (by
        rw [mul_assoc]
        change powerWeight D κ₁ (m+r+1)*powerRate c m r L j _ p.1≤_
        exact mul_le_mul_of_nonneg_right (weight_mono hD.le (le_max_right _ _) (min_le_right _ _) _)
          (by unfold powerRate; positivity))
    rw [mul_assoc]
    exact auxiliary_cauchy_after_thermal hU (hregular (m+r) L) I j hρ subη bd

end
end LinIsing.UISDC.Noncollinear

/- UISDCNoncollinearOddDisks -/

/-! At the negative noncollinear endpoint, odd total momentum precludes a
constant configuration. The estimate below holds along the entire interval
of energies and for the whole parameter family. It uses the actual
dependent last angle and the physical thermal derivative on complex disks. -/
namespace LinIsing.UISDC.Noncollinear
noncomputable section
open Set Metric Filter Complex Negative BoundaryJets.Tails
open scoped Topology BigOperators

theorem shifted_short_cos (x : ℝ) :
    Complex.cos ((Real.pi+transferShortAngle (x-Real.pi):ℝ):ℂ)=Complex.cos (x:ℂ) := by
  rw [←Complex.ofReal_cos,←Complex.ofReal_cos,transferShortAngle_formula]
  congr 1
  rw [show Real.pi+((x-Real.pi)-(toIocDiv Real.two_pi_pos (-Real.pi) (x-Real.pi):ℝ)*(2*Real.pi))=
      x-(toIocDiv Real.two_pi_pos (-Real.pi) (x-Real.pi):ℝ)*(2*Real.pi) by ring,
    Real.cos_sub_int_mul_two_pi]

/-- At height zero take the limit of the same physical branch vertically
from the upper side. The transverse parameter can be held fixed for this
one-point inequality. -/
theorem odd_closed_attenuation {β c : ℝ}
    (high : ∀ h B : ℂ,0<h.im → h.im≤1 → β≤endpoint true*B.im →
      ∀ x : ℝ,|x|≤Real.pi → c*(h.im+x^2)≤(gamma true h B (baseAngle true+x:ℝ)).re)
    {h B : ℂ} (hy : h.im∈Icc (0:ℝ) 1) (hB : β≤endpoint true*B.im)
    (hg : ∀ q : ℝ,AnalyticAt ℂ arcoshLift (W true h B q)) (q : ℝ) :
    c*(h.im+(transferShortAngle (q-Real.pi))^2)≤(gamma true h B q).re := by
  let x:=transferShortAngle (q-Real.pi)
  let t : ℝ:=baseAngle true+x
  have ex : gamma true h B t=gamma true h B q := by
    simp only [gamma,W,t,baseAngle,ite_true,x,shifted_short_cos]
  rw [←ex]
  change c*(h.im+x^2)≤(gamma true h B t).re
  rcases hy.1.eq_or_lt with hz|hz
  · let g:=fun u : ℂ=>gamma true (h-I*u) B t
    have ha : ContinuousAt g 0 := by
      have E : W true (h-I*0) B (t:ℂ)=W true h B (t:ℂ) := by simp
      have inner : ContinuousAt (fun u : ℂ=>W true (h-I*u) B (t:ℂ)) 0 := by unfold W;fun_prop
      exact ((E.symm ▸ hg t).continuousAt).comp (g:=arcoshLift) (f:=fun u : ℂ=>W true (h-I*u) B (t:ℂ)) inner
    have bd (e : ℝ) (he : 0<e) (he' : e<1) : c*(e+x^2)≤(g (-(e:ℂ))).re := by
      have im : (h-I*(-(e:ℂ))).im=e := by simp [mul_im,hz.symm]
      simpa only [g,t,im] using high (h-I*(-(e:ℂ))) B (im.symm ▸ he) (im.symm ▸ he'.le)
        hB x (transferShortAngle_abs_le _)
    simpa only [g,mul_zero,sub_zero,hz.symm,zero_add] using damping_at_endpoint zero_lt_one ha bd
  · exact high h B hz hy.2 hB x (transferShortAngle_abs_le _)

def oddGamma {s : ℕ} (F : Collar.Family s) (η : Fin s→ℂ) {m : ℕ}
    (x : Fin m→ℝ) (z : ℂ) : ℂ :=
  ∑ i,gamma true z (F.chart z η) (Angular.constrainedAngles 0 x i)

theorem odd_gamma_disks {s : ℕ} (F : Collar.Family s) (hF : Collar.Admissible F)
    (hneg : F.negativeEndpoint=true) :
    ∃ U : Set (ParameterPoint s),IsOpen U ∧ familyBase F⊆U ∧
    ∃ y>0,y≤1 ∧ ∃ a>0,∃ c>0,∃ κ>0,∃ A>0,
      (∀ p∈U,AnalyticAt ℂ (fun w=>F.chart w p.2) p.1 ∧ F.chart p.1 p.2∈slitPlane ∧ 0<endpoint true*(F.chart p.1 p.2).im ∧
        (∀ q : ℝ,AnalyticAt ℂ arcoshLift (W true p.1 (F.chart p.1 p.2) q)) ∧
        (∀ q r : ℝ,1-rho true p.1 (F.chart p.1 p.2) q*rho true p.1 (F.chart p.1 p.2) r≠0)) ∧
      (∀ m : ℕ,∀ p∈U,∀ q : Fin (1+m)→ℝ,‖filledNumerator 1 m true p.1 (F.chart p.1 p.2)
        (chosenLog F.logSheet (F.chart p.1 p.2)) (fun i=>(q i:ℂ))‖≤A^(1+m)*Real.exp (-κ*((1+m:ℕ):ℝ)^2)) ∧
      ∀ η∈closure (Collar.parameterSet F),∀ z∈Transfer.closedRectangle (F.a-y) (F.b+y) y,
      ∀ m : ℕ,Odd (m+1) → ∀ w∈closedBall z (a*(z.im+1/((m+1:ℕ):ℝ)^2)),
        (w,η)∈U ∧ ∀ x : Fin m→ℝ,
          AnalyticAt ℂ (oddGamma F η x) w ∧
          c*(((m+1:ℕ):ℝ)*z.im+Real.pi^2/((m+1:ℕ):ℝ))≤(oddGamma F η x w).re := by
  obtain ⟨U,hU,hbase,β,hβ,M,hM,κ,hκ,hchart,hγ,hd,hnum⟩:=physical_transfer_family F hF
  obtain ⟨R,hR,hR1,hT⟩:=common_thermal_rectangle hF hU hbase
  rw [hneg] at hchart hγ hd hnum
  obtain ⟨b,hb,att⟩:=signed_inward_damping true hβ
  obtain ⟨A,hA,hN⟩:=hnum 1
  let a:=min (R/2) (b/(2*(M+1)))
  have hMp : 0<M+1 := by linarith
  have ha : 0<a := lt_min (half_pos hR) (div_pos hb (by positivity))
  have hMa : M*a≤b/2 := by
    have h := (le_div_iff₀ (show 0<2*(M+1) by positivity)).mp (min_le_right (R/2) (b/(2*(M+1))))
    change a*(2*(M+1))≤b at h
    nlinarith only [h,ha.le]
  have regular (p) (hp : p∈U) := scalar_chart_analytic F hU (fun _ hh=>(hchart _ hh).1) hp
  refine ⟨U,hU,hbase,R,hR,hR1,a,ha,b/2,half_pos hb,κ,hκ,A,hA,?_,hN,?_⟩
  · intro p hp
    exact ⟨regular p hp,(hchart p hp).2.1,hβ.trans_le (hchart p hp).2.2,fun q=>(hγ p hp q).1,hd p hp⟩
  intro η hη z hz m ho w hw
  let n : ℝ:=(m+1:ℕ)
  have hn : 1≤n := by dsimp only [n];exact_mod_cast (show 1≤m+1 by omega)
  have hn' : 0<n := zero_lt_one.trans_le hn
  have hn₂ : (1:ℝ)≤n^2 := by nlinarith only [hn,sq_nonneg (n-1)]
  have hrad : a*(z.im+1/n^2)≤R := by
    have h₁ : 1/n^2≤1 := (div_le_iff₀ (sq_pos_of_pos hn')).mpr (by simpa only [one_mul] using hn₂)
    have h₂ := mul_le_mul_of_nonneg_left (add_le_add (hz.2.2.trans hR1) h₁) ha.le
    have h₃ : a≤R/2 := min_le_left _ _
    linarith only [h₂,h₃]
  have hw' : w∈closedBall z R := closedBall_subset_closedBall hrad hw
  have sub : ∀ t∈closedBall z R,(t,η)∈U := hT η hη z hz
  have atz := sub z (mem_closedBall_self hR.le)
  refine ⟨sub w hw',?_⟩
  intro x
  let q:=Angular.constrainedAngles 0 x
  let G := fun i (u : ℂ)=>gamma true u (F.chart u η) (q i)
  have Ghol (i : Fin (m+1)) (u) (hu : u∈closedBall z R) : AnalyticAt ℂ (G i) u :=
    ((hγ (u,η) (sub u hu) (q i)).1).comp_of_eq
      (analyticAt_id.add ((regular _ (sub u hu)).mul analyticAt_const)) rfl
  have bnd (i : Fin (m+1)) := odd_closed_attenuation att
    ⟨hz.2.1,hz.2.2.trans hR1⟩ (hchart (z,η) atz).2.2 (fun q=>(hγ _ atz q).1) (q i)
  have hmass : Real.pi^2/n≤∑ i,physicalShortDisplacements x i^2 := (physical_winding_shape ho x).2.2.2.1
  have hs := Finset.sum_le_sum (s:=Finset.univ) (fun i _=>bnd i)
  change (∑ i,b*(z.im+physicalShortDisplacements x i^2))≤∑ i,(G i z).re at hs
  rw [←Finset.mul_sum,Finset.sum_add_distrib] at hs
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hs
  have hsum : AnalyticOnNhd ℂ (fun u=>∑ i,G i u) (closedBall z R) :=
    fun u hu=>Finset.analyticAt_fun_sum Finset.univ (fun i _=>Ghol i u hu)
  have herr := transfer_log_real_lower hsum
    (fun u hu=>transfer_sum_deriv_bound Ghol (fun i t ht=>(hγ (t,η) (sub t ht) (q i)).2) hu)
    (mem_closedBall_self hR.le) hw'
  have hdist:=mem_closedBall.mp hw
  rw [dist_eq_norm] at hdist
  have hπ : 1≤Real.pi^2 := by nlinarith only [Real.pi_gt_three,sq_nonneg (Real.pi-1)]
  have diff : (n*M)*‖w-z‖≤(b/2)*(n*z.im+Real.pi^2/n) := by
    calc _≤(n*M)*(a*(z.im+1/n^2)) := mul_le_mul_of_nonneg_left hdist (mul_nonneg hn'.le hM)
         _=(M*a)*(n*z.im+1/n) := by field_simp
         _≤(b/2)*(n*z.im+1/n) := mul_le_mul_of_nonneg_right hMa
           (add_nonneg (mul_nonneg hn'.le hz.2.1) (by positivity))
         _≤_ := mul_le_mul_of_nonneg_left (add_le_add_right (div_le_div_of_nonneg_right hπ hn'.le) _)
           (half_pos hb).le
  refine ⟨hsum w hw',?_⟩
  change b/2*(n*z.im+Real.pi^2/n)≤(∑ i,G i w).re
  simp only [Complex.re_sum] at herr ⊢
  change (∑ i,(G i z).re)-(n*M)*‖w-z‖≤∑ i,(G i w).re at herr
  change b*(n*z.im+∑ i,physicalShortDisplacements x i^2)≤_ at hs
  linarith only [hs,herr,diff,mul_le_mul_of_nonneg_left hmass hb.le]

end
end LinIsing.UISDC.Noncollinear

/- UISDCNoncollinearOddKernel -/

/-! The physical particle integral on each negative-odd disk. The
same thermal sum that gives its denominator gap controls the coth
factor; the remaining numerator is the full angular density. -/
namespace LinIsing.UISDC.Noncollinear
noncomputable section
open Set Filter Metric MeasureTheory Complex Negative BoundaryJets.Tails
open scoped Topology BigOperators

theorem finite_kernel_regular (m : ℕ) (neg : Bool) (sheet : ℤ) {B : ℂ→ℂ} {z : ℂ}
    (hB : AnalyticAt ℂ B z) (hs : B z∈slitPlane)
    (hg : ∀ x : ℝ,AnalyticAt ℂ arcoshLift (W neg z (B z) x))
    (hd : ∀ x y : ℝ,1-rho neg z (B z) x*rho neg z (B z) y≠0)
    (x : Fin m→ℝ) (hgap : 1-(∏ i,rho neg z (B z) (realSection m x i))≠0) :
    AnalyticAt ℂ (finiteKernel (m+1) neg sheet B) (z,realSection m x) := by
  let n:=m+1
  let v:=(z,realSection m x)
  let X:=ℂ×(Fin n→ℂ)
  let f:=fun w : X=>((w.1,B w.1),w.2)
  have hc : AnalyticAt ℂ (fun w : X=>B w.1) v := hB.comp (f:=Prod.fst) (x:=v) analyticAt_fst
  have ha : AnalyticAt ℂ f v := (analyticAt_fst.prod hc).prod analyticAt_snd
  have hraw := (raw_power_analytic n neg sheet 0 (z,B z) (realSection m x) hs
    (fun i=>hg (Angular.constrainedAngles 0 x i)) (fun i j=>hd (Angular.constrainedAngles 0 x i) (Angular.constrainedAngles 0 x j))).comp (f:=f) (x:=v) ha
  have hq (i : Fin n) : AnalyticAt ℂ (fun w : X=>w.2 i) v :=
    ((ContinuousLinearMap.proj i : (Fin n→ℂ) →L[ℂ] ℂ).comp
      (ContinuousLinearMap.snd ℂ ℂ (Fin n→ℂ))).analyticAt _
  have hu (i : Fin n) : AnalyticAt ℂ (fun w : X=>rho neg w.1 (B w.1) (w.2 i)) v :=
    (upperRoot_analytic_of_germ (hg (Angular.constrainedAngles 0 x i))).comp_of_eq
      (analyticAt_fst.add (hc.mul (analyticAt_const.sub (Complex.analyticAt_cos.comp (hq i))))) rfl
  have hZ:=Finset.analyticAt_fun_prod Finset.univ (fun i _=>hu i)
  have hOne : AnalyticAt ℂ (fun _ : X=>(1:ℂ)) v:=analyticAt_const
  have hD:=((hOne.add hZ).div (hOne.sub hZ) hgap).mul hraw
  convert hD using 1
  funext w
  simp [finiteKernel,rawPowerDensity,Function.comp_def,f,n,mul_assoc]

theorem numerator_one_block_bound (m : ℕ) (neg : Bool) {z B logB : ℂ} (hL : exp logB=B)
    (hd : ∀ x y : ℝ,1-rho neg z B x*rho neg z B y≠0) {A κ : ℝ}
    (hb : ∀ q : Fin (1+m)→ℝ,‖filledNumerator 1 m neg z B logB (fun i=>(q i:ℂ))‖
      ≤A^(1+m)*Real.exp (-κ*((1+m:ℕ):ℝ)^2)) (q : Fin (m+1)→ℝ) :
    ‖numerator neg z B logB (fun i=>(q i:ℂ))‖≤
      A^(m+1)*Real.exp (-κ*((m+1:ℕ):ℝ)^2) := by
  let e : 1+m=m+1:=Nat.add_comm _ _
  let a:=fun i : Fin (1+m)=>q (finCongr e i)
  have eq:=numerator_factorization 1 m neg z B logB hL (fun i=>(a i:ℂ)) (fun i j=>hd (a i) (a j))
  have h:=hb a
  have one : retainedZeros 1 m (fun i=>(a i:ℂ))=1 := by simp [retainedZeros,ManuscriptCauchy.unordered]
  rw [one,one_mul] at eq
  rw [←eq] at h
  rw [←numerator_cast e neg z B logB (fun i=>(q i:ℂ))]
  simpa only [a,e] using h

theorem odd_particle_disks {s : ℕ} (F : Collar.Family s) (hF : Collar.Admissible F)
    (hneg : F.negativeEndpoint=true) :
    ∃ y>0,y≤1 ∧ ∃ a>0,∃ A>0,∃ κ>0,∃ L>0,
      ∀ η∈closure (Collar.parameterSet F),∀ z∈Transfer.closedRectangle (F.a-y) (F.b+y) y,
        (0<z.im → ∀ᶠ t in 𝓝 z,0<t.im ∧ 0<endpoint true*(F.chart t η).im) ∧
        ∀ m : ℕ,Odd (m+1) →
          let n : ℝ:=(m+1:ℕ)
          let f:=extendedHead m true F.logSheet (fun t=>F.chart t η)
          ∀ w∈closedBall z (a*(z.im+1/n^2)),AnalyticAt ℂ f w ∧
            ‖f w‖≤L*n*(A^(m+1)*Real.exp (-κ*n^2)) := by
  obtain ⟨U,hU,_,y,hy,hy₁,a,ha,c,hc,κ,hκ,A,hA,hreg,hnum,hG⟩:=odd_gamma_disks F hF hneg
  let L:=1+2/c
  have hL : 0<L := by dsimp [L];positivity
  refine ⟨y,hy,hy₁,a,ha,A,hA,κ,hκ,L,hL,?_⟩
  intro η hη z hz
  let B:=fun t=>F.chart t η
  have hbase : (z,η)∈U := (hG η hη z hz 0 (by decide) z (mem_closedBall_self
    (mul_nonneg ha.le (add_nonneg hz.2.1 (by positivity))))).1
  constructor
  · intro hy'
    have ht:=Complex.continuous_im.continuousAt.eventually (Ioi_mem_nhds hy')
    have hbu:=(continuous_id.prodMk (continuous_const (y:=η))).continuousAt.preimage_mem_nhds (hU.mem_nhds hbase)
    filter_upwards [ht,hbu] with w hw hu
    exact ⟨hw,(hreg (w,η) hu).2.2.1⟩
  intro m ho
  let n : ℝ:=(m+1:ℕ)
  have hn : 1≤n := by dsimp only [n];exact_mod_cast (show 1≤m+1 by omega)
  have hn' : 0<n := zero_lt_one.trans_le hn
  let f:=extendedHead m true F.logSheet B
  change ∀ w∈closedBall z (a*(z.im+1/n^2)),AnalyticAt ℂ f w ∧ ‖f w‖≤L*n*(A^(m+1)*Real.exp (-κ*n^2))
  intro w hw
  obtain ⟨hu,all⟩:=hG η hη z hz m ho w hw
  obtain ⟨hb,hs,_,hγ,hd⟩:=hreg (w,η) hu
  let S := A^(m+1)*Real.exp (-κ*n^2)
  let M := L*n*S
  have hS : 0<S := mul_pos (pow_pos hA _) (Real.exp_pos _)
  have hM : 0<M := mul_pos (mul_pos hL hn') hS
  have field (x : Fin m→ℝ) :
      1-∏ i,rho true w (B w) (realSection m x i)≠0 ∧
      ‖(1+∏ i,rho true w (B w) (realSection m x i))/(1-∏ i,rho true w (B w) (realSection m x i))‖≤L*n := by
    let G:=oddGamma F η x w
    have he : exp (-G)=∏ i,rho true w (B w) (realSection m x i) := by
      simp only [G,oddGamma,←Finset.sum_neg_distrib,Complex.exp_sum,realSection,gamma,exp_neg_arcoshLift,rho,B]
    have hp : (1:ℝ)≤Real.pi^2 := by nlinarith only [Real.pi_gt_three,sq_nonneg (Real.pi-1)]
    have hsmall : c/n≤G.re := by
      have hπ:=div_le_div_of_nonneg_right hp hn'.le
      have := mul_le_mul_of_nonneg_left
        (show 1/n≤n*z.im+Real.pi^2/n by linarith only [hπ,mul_nonneg hn'.le hz.2.1]) hc.le
      calc c/n ≤ c*(n*z.im+Real.pi^2/n) := by simpa only [mul_one_div] using this
           _ ≤ G.re := (all x).2
    have hRp : 0<c/n := div_pos hc hn'
    obtain ⟨hd',hm⟩:=coth_on_right_half (hRp.trans_le hsmall)
    rw [he] at hd' hm
    refine ⟨hd',hm.trans ?_⟩
    have H:=div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤2) hRp hsmall
    have heq : 2/(c/n)=(2/c)*n := by field_simp
    rw [heq] at H
    dsimp only [L]
    nlinarith only [H,hn]
  have bound (x : Fin m→ℝ) : ‖finiteKernel (m+1) true F.logSheet B (w,realSection m x)‖≤M := by
    let q:=realSection m x
    have fac:=numerator_factorization (m+1) 0 true w (B w) _ (exp_chosenLog F.logSheet (slitPlane_ne_zero hs)) q
      (fun i j=>hd (Angular.constrainedAngles 0 x i) (Angular.constrainedAngles 0 x j))
    have hn₀:=numerator_one_block_bound m true (exp_chosenLog F.logSheet (slitPlane_ne_zero hs))
      hd (hnum m (w,η) hu) (Angular.constrainedAngles 0 x)
    unfold finiteKernel
    dsimp only
    rw [mul_assoc,←fac,norm_mul]
    exact mul_le_mul (field x).2 hn₀ (norm_nonneg _) (mul_nonneg hL.le hn'.le)
  refine ⟨analyticAt_const.mul (compact_integral_analyticAt (ISO.cube_compact m) (real_section_continuous m) _
    (fun x _=>finite_kernel_regular m true F.logSheet hb hs hγ hd x (field x).1)),?_⟩
  have h := norm_setIntegral_le_of_norm_le_const (μ:=volume) (f:=fun x=>finiteKernel (m+1) true F.logSheet B (w,realSection m x))
    (ISO.cube_compact m).measure_lt_top (fun x _=>bound x)
  rw [ISO.angle_cube_real_volume] at h
  change ‖(((m+1).factorial:ℂ)*(2*(Real.pi:ℂ))^m)⁻¹*(∫ x in ISO.angularCube m,_)‖≤M
  have posV : 0<(2*Real.pi)^m := pow_pos (by positivity) m
  have hN : 1≤((m+1).factorial:ℝ) := by exact_mod_cast (show 1≤(m+1).factorial by exact Nat.factorial_pos _)
  rw [norm_mul,show ‖(((m+1).factorial:ℂ)*(2*(Real.pi:ℂ))^m)⁻¹‖=(((m+1).factorial:ℝ)*(2*Real.pi)^m)⁻¹
    by simp [norm_pow,Complex.norm_real,abs_of_nonneg Real.pi_nonneg]]
  apply (mul_le_mul_of_nonneg_left h (inv_nonneg.mpr (mul_nonneg (by positivity) posV.le))).trans
  rw [inv_mul_eq_div]
  apply (div_le_iff₀ (mul_pos (zero_lt_one.trans_le hN) posV)).mpr
  nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hN hM.le) posV.le]

end
end LinIsing.UISDC.Noncollinear

/- UISDCNoncollinearOddTrace -/

/-! All finite derivative orders of the full negative odd sum extend
continuously to the entire edge interval. Local disks for a fixed
interior point have a radius independent of the particle number;
on the boundary the same Cauchy argument costs a power of N². -/
namespace LinIsing.UISDC.Noncollinear
noncomputable section
open Set Filter Metric Complex Negative BoundaryJets.Tails
open scoped Topology BigOperators

def oddExtended {s : ℕ} (F : Collar.Family s) (η : Fin s→ℂ) : ℕ→ℂ→ℂ
  | 0=>0
  | m+1=>if Odd (m+1) then extendedHead m true F.logSheet (fun z=>F.chart z η) else 0

theorem odd_extended_sum_eq {s : ℕ} (F : Collar.Family s) (hn : F.negativeEndpoint=true)
    (η : Fin s→ℂ) {t : ℂ} (ht : 0<t.im) (hb : 0<endpoint true*(F.chart t η).im) :
    Collar.mixedTail F 1 t η=∑' N,oddExtended F η N t := by
  unfold Collar.mixedTail Collar.tail
  apply tsum_congr
  intro N
  cases N with
  | zero => simp [Collar.keep,Collar.physicalParity,oddExtended]
  | succ m =>
    have he:=extended_head_physical m true F.logSheet (fun w=>F.chart w η) ht hb
    by_cases ho : Odd (m+1)
    · have hm := Nat.odd_iff.mp ho
      simpa [Collar.keep,Collar.physicalParity,Collar.coeff,hn,oddExtended,ho,hm] using he.symm
    · have hm : (m+1)%2≠1 := fun h=>ho (Nat.odd_iff.mpr h)
      simp [Collar.keep,Collar.physicalParity,oddExtended,hm,ho]

theorem complete_negative_odd_trace {s : ℕ} (F : Collar.Family s) (hF : Collar.Admissible F)
    (hneg : F.negativeEndpoint=true) :
    ∃ y>0,∀ η∈closure (Collar.parameterSet F),∀ j : ℕ,
      let f := oddExtended F η
      let T := fun z=>∑' N,iteratedDeriv j (f N) z
      ContinuousOn T (Collar.strip F.a F.b y) ∧
      EqOn T (iteratedDeriv j (fun z=>Collar.mixedTail F 1 z η)) (Collar.inside F.a F.b y) := by
  obtain ⟨y,hy,_,a,ha,A,hA,κ,hκ,L,hL,all⟩:=odd_particle_disks F hF hneg
  refine ⟨y,hy,?_⟩
  intro η hη j
  let f:=oddExtended F η
  let M:=fun N : ℕ=>L*(N:ℝ)*(A^N*Real.exp (-κ*(N:ℝ)^2))
  have hM : Summable M := by
    simpa only [particleJetMajorant,pow_zero,one_mul,M] using summable_particle_majorant hA hκ 1 L 0
  let V:=fun N : ℕ=>(j.factorial:ℝ)*particleJetMajorant A (2/a) κ L j N
  have hV : Summable V := (summable_particle_majorant hA hκ (2/a) L j).mul_left _
  have hV₀ (N : ℕ) : 0≤V N := by dsimp only [V,particleJetMajorant];positivity
  have hM₀ (N : ℕ) : 0≤M N := by dsimp only [M];positivity
  have incl {z : ℂ} (hz : z∈Collar.strip F.a F.b y) :
      z∈Transfer.closedRectangle (F.a-y) (F.b+y) y :=
    ⟨⟨by linarith only [hz.1.1,hy],by linarith only [hz.1.2,hy]⟩,hz.2⟩
  have H (N : ℕ) (z : ℂ) (hz : z∈Collar.strip F.a F.b y) :
      AnalyticAt ℂ (f N) z ∧ ‖iteratedDeriv j (f N) z‖≤V N := by
    cases N with
    | zero => simpa only [f,oddExtended,iteratedDeriv_const_zero,norm_zero] using
        And.intro (show AnalyticAt ℂ (0:ℂ→ℂ) z from analyticAt_const) (hV₀ 0)
    | succ m =>
      by_cases ho : Odd (m+1)
      · let n : ℝ:=(m+1:ℕ)
        let r:=a*(z.im+1/n^2)
        have hn : 0<n := by dsimp [n];positivity
        have hr : 0<r := mul_pos ha (add_pos_of_nonneg_of_pos hz.2.1 (by positivity))
        obtain ⟨_,hh⟩:=all η hη z (incl hz)
        have bd:=hh m ho
        have eqf : f (m+1)=extendedHead m true F.logSheet (fun z=>F.chart z η) := ite_eq_left ho
        rw [eqf]
        have h:=uniform_disk_jet_bound (f:=extendedHead m true F.logSheet (fun z=>F.chart z η))
          hr (fun w hw=>(bd w hw).1) (fun w hw=>(bd w hw).2) (mem_closedBall_self (half_pos hr).le) j
        have hrate : (r/2)⁻¹≤(2/a)*n^2 := by
          apply (inv_le_iff_one_le_mul₀ (half_pos hr)).mpr
          have heq : (r/2)*(2/a*n^2)=z.im*n^2+1 := by dsimp only [r];field_simp
          linarith only [heq,mul_nonneg hz.2.1 (sq_nonneg n)]
        refine ⟨(bd z (mem_closedBall_self hr.le)).1,h.trans ?_⟩
        change (j.factorial:ℝ)*M (m+1)/(r/2)^j≤(j.factorial:ℝ)*((2/a*n^2)^j*M (m+1))
        rw [div_eq_mul_inv,←inv_pow]
        grw [pow_le_pow_left₀ (inv_nonneg.mpr (half_pos hr).le) hrate j]
        exact le_of_eq (by ring)
      · have eqf : f (m+1)=0 := ite_eq_right ho
        rw [eqf]
        simpa only [iteratedDeriv_const_zero,norm_zero] using
          And.intro (show AnalyticAt ℂ (0:ℂ→ℂ) z from analyticAt_const) (hV₀ (m+1))
  refine ⟨continuousOn_tsum (fun N z hz=>(analytic_iterated_particle (H N z hz).1 j).continuousAt.continuousWithinAt)
    hV (fun N z hz=>(H N z hz).2),?_⟩
  intro z hz
  obtain ⟨hside,hh⟩:=all η hη z (incl hz.1)
  have eq : (fun t=>Collar.mixedTail F 1 t η)=ᶠ[𝓝 z] (fun t=>∑' N,f N t) :=
    (hside hz.2).mono fun t ht=>odd_extended_sum_eq F hneg η ht.1 ht.2
  let R:=a*z.im
  have hR : 0<R := mul_pos ha hz.2
  have disk (N : ℕ) (w : ℂ) (hw : w∈closedBall z R) : AnalyticAt ℂ (f N) w ∧ ‖f N w‖≤M N := by
    cases N with
    | zero => simpa [f,oddExtended] using And.intro (show AnalyticAt ℂ (0:ℂ→ℂ) w from analyticAt_const) (hM₀ 0)
    | succ m =>
      by_cases ho : Odd (m+1)
      · have hsub : closedBall z R⊆closedBall z (a*(z.im+1/((m+1:ℕ):ℝ)^2)) :=
          closedBall_subset_closedBall (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) ha.le)
        simpa only [f,oddExtended,ite_eq_left ho,M] using hh m ho w (hsub hw)
      · simp only [f,oddExtended,ite_eq_right ho,Pi.zero_apply,norm_zero]
        exact ⟨analyticAt_const,hM₀ _⟩
  rw [eq.iteratedDeriv_eq]
  exact (uniform_disk_iteratedDeriv_tsum (f:=f) hR hM (fun N t ht=>(disk N t ht).1)
    (fun N t ht=>(disk N t ht).2) (mem_ball_self (half_pos hR)) j).symm

end
end LinIsing.UISDC.Noncollinear

/- UISDCNoncollinearInteriorSeries -/

/-! Uniform normal convergence in the full open side. Each interior point
has a complex temperature and auxiliary ball on which the transfer ratio
is strictly below one for every angle. This remains a neighborhood when
the given real interval or auxiliary compact set has empty interior. -/
namespace LinIsing.UISDC.Noncollinear
noncomputable section
open Set Filter Metric Complex MeasureTheory BoundaryJets.Tails Negative
open scoped Topology BigOperators

theorem periodic_base_gamma (neg : Bool) (h B : ℂ) (q : ℝ) :
    gamma neg h B (baseAngle neg+transferShortAngle (q-baseAngle neg):ℝ)=gamma neg h B q := by
  have hc : Real.cos (baseAngle neg+transferShortAngle (q-baseAngle neg))=Real.cos q := by
    rw [transferShortAngle_formula]
    rw [show baseAngle neg+((q-baseAngle neg)-
      (toIocDiv Real.two_pi_pos (-Real.pi) (q-baseAngle neg):ℝ)*(2*Real.pi))=
      q-(toIocDiv Real.two_pi_pos (-Real.pi) (q-baseAngle neg):ℝ)*(2*Real.pi) by ring,
      Real.cos_sub_int_mul_two_pi]
  unfold gamma W
  simp only [←Complex.ofReal_cos,hc]

theorem geometric_physical_power {m : ℕ} {neg : Bool} {z B logB : ℂ} {κ A u : ℝ}
    (_hA : 0≤A) (hu : 0≤u) (hD : ∀ t : ℝ,u≤(gamma neg z B t).re)
    (hN : ∀ q : Fin (m+1)→ℝ,‖numerator neg z B logB (fun i=>(q i:ℂ))‖≤
      A^(m+1)*Real.exp (-κ*((m+1:ℕ):ℝ)^2)) (L : ℕ) :
    ‖physicalPower m neg z B logB L‖≤powerWeight A κ (m+1)*Real.exp (-u)^L := by
  let v:=Real.exp (-u)
  have hv : 0≤v := (Real.exp_pos _).le
  have hv1 : v≤1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu)
  have root (t : ℝ) : ‖exp (-gamma neg z B t)‖≤v := by
    rw [Complex.norm_exp,Complex.neg_re]
    exact Real.exp_le_exp.mpr (neg_le_neg (hD t))
  have hZ (q : Fin (m+1)→ℝ) : ‖physicalZ neg z B q‖≤v := by
    unfold physicalZ
    rw [norm_prod,Fin.prod_univ_castSucc]
    have hp := Finset.prod_le_one₀ (s:=Finset.univ (α:=Fin m))
      (fun i _=>norm_nonneg (exp (-gamma neg z B (q i.castSucc))))
      (fun i _=>(root _).trans hv1)
    simpa only [one_mul] using mul_le_mul hp (root (q (Fin.last m))) (norm_nonneg _) zero_le_one
  let H := fun x : Fin m→ℝ=>physicalZ neg z B (Angular.constrainedAngles 0 x)^L*
    numerator neg z B logB (realSection m x)
  let M := A^(m+1)*Real.exp (-κ*((m+1:ℕ):ℝ)^2)
  have bound (x : Fin m→ℝ) : ‖H x‖≤v^L*M := by
    simp only [H,norm_mul,norm_pow]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hZ _) _) (hN _) (norm_nonneg _) (pow_nonneg hv _)
  have integ := norm_setIntegral_le_of_norm_le_const (f:=H) (μ:=volume)
    (ISO.cube_compact m).measure_lt_top (fun x _=>bound x)
  rw [ISO.angle_cube_real_volume] at integ
  unfold physicalPower
  rw [setIntegral_congr_set (angular_cube_ae m),norm_mul]
  have scale : ‖(((m+1).factorial:ℂ)*(2*(Real.pi:ℂ))^m)⁻¹‖=
      (((m+1).factorial:ℝ)*(2*Real.pi)^m)⁻¹ := by
    simp [norm_pow,Complex.norm_real,abs_of_nonneg Real.pi_nonneg]
  rw [scale]
  apply (mul_le_mul_of_nonneg_left integ (by positivity)).trans_eq
  unfold powerWeight
  dsimp only [M,v]
  have hfac : ((m+1).factorial:ℝ)≠0 := by exact_mod_cast Nat.factorial_ne_zero (m+1)
  field_simp [hfac,Real.pi_ne_zero]

/-- A single local product majorant works for all the actual particle and
power indices. Its two factors are respectively a factorial-Gaussian
sequence and an interior geometric sequence. -/
theorem normal_physical_powers {d : ℕ} (F : Collar.Family d) (hF : Collar.Admissible F) :
    ∃ U : Set (ParameterPoint d),IsOpen U ∧ familyBase F⊆U ∧
    let V:=U∩{p : ParameterPoint d | 0<p.1.im ∧ p.1.im<1}
    (∀ m L,DifferentiableOn ℂ (familyPower F m L) U) ∧
    (∀ p∈U,F.chart p.1 p.2∈slitPlane ∧ 0<endpoint F.negativeEndpoint*(F.chart p.1 p.2).im) ∧
    (∀ m L,∀ p∈U,familyPower F m L p=
      physicalPower m F.negativeEndpoint p.1 (F.chart p.1 p.2) (chosenLog F.logSheet (F.chart p.1 p.2)) L) ∧
    ∀ x∈V,∃ s>0,closedBall x s⊆V ∧ ∃ W : ℕ→ℝ,Summable W ∧ (∀ n,0≤W n) ∧
      ∃ t : ℝ,0≤t ∧ t<1 ∧ ∀ m L,∀ w∈closedBall x s,‖familyPower F m L w‖≤W m*t^L := by
  obtain ⟨U,hU,hbase,_,_,_,_,hpower⟩:=joint_physical_powers F hF
  obtain ⟨U',hU',hbase',β,hβ,_,_,κ,hκ,hchart,_,hden,hnum⟩:=physical_transfer_family F hF
  obtain ⟨c,hc,damp⟩:=signed_inward_damping F.negativeEndpoint hβ
  obtain ⟨A,hA,hN⟩:=hnum 1
  let V:= (U∩U')∩{p : ParameterPoint d | 0<p.1.im ∧ p.1.im<1}
  have hi : Continuous (fun p : ParameterPoint d=>p.1.im) := continuous_im.comp continuous_fst
  have hV : IsOpen V := (hU.inter hU').inter ((isOpen_lt continuous_const hi).inter
    (isOpen_lt hi continuous_const))
  refine ⟨U∩U',hU.inter hU',?_,fun m L=>(hpower m L).1.mono inter_subset_left,?_,?_,?_⟩
  · intro p hp
    exact ⟨hbase hp,hbase' hp⟩
  · intro p hp
    exact ⟨(hchart _ hp.2).2.1,hβ.trans_le (hchart _ hp.2).2.2⟩
  · intro m L p hp
    exact (hpower m L).2.1 p hp.1
  intro x hx
  let b:=x.1.im/2
  have hb : 0<b := half_pos hx.2.1
  have hnear : V∩{p : ParameterPoint d | b<p.1.im}∈𝓝 x :=
    (hV.inter (isOpen_lt continuous_const hi)).mem_nhds ⟨hx,half_lt_self hx.2.1⟩
  obtain ⟨s,hs,hd⟩:=Metric.nhds_basis_closedBall.mem_iff.mp hnear
  let W:=fun m : ℕ=>powerWeight A κ (m+1)
  let u:=c*b
  have hu : 0<u := mul_pos hc hb
  have hsum : Summable W := by
    simpa only [zero_add,W,powerWeight] using transfer_weight_summable hA.le hκ.le 0
  refine ⟨s,hs,fun w hw=>(hd hw).1,W,hsum,fun _=>by unfold W powerWeight;positivity,
    Real.exp (-u),(Real.exp_pos _).le,Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hu),?_⟩
  intro m L w hw
  obtain ⟨hwV,hwb⟩:=hd hw
  have hwu:=hwV.1.2
  rw [(hpower m L).2.1 w hwV.1.1]
  apply geometric_physical_power hA.le hu.le
  · intro t
    let q:=transferShortAngle (t-baseAngle F.negativeEndpoint)
    have H:=damp w.1 (F.chart w.1 w.2) hwV.2.1 hwV.2.2.le (hchart _ hwu).2.2 q
      (transferShortAngle_abs_le _)
    rw [←periodic_base_gamma F.negativeEndpoint w.1 (F.chart w.1 w.2) t]
    apply (mul_le_mul_of_nonneg_left (hwb.le.trans (le_add_of_nonneg_right (sq_nonneg q))) hc.le).trans H
  · exact numerator_one_block_bound m F.negativeEndpoint
      (exp_chosenLog _ (slitPlane_ne_zero (hchart _ hwu).2.1)) (hden _ hwu) (hN m w hwu)

end
end LinIsing.UISDC.Noncollinear

/- UISDCNoncollinearInteriorJets -/

/-! Identification with the mixed derivatives of the original coefficient
and of its physical parity sum. A summable geometric bound on an open
neighborhood permits differentiation before either sum is evaluated. -/
namespace LinIsing.UISDC.Noncollinear
noncomputable section
open Set Filter Metric Complex Negative
open scoped Topology BigOperators

theorem eqOn_mixed_jet {d : ℕ} {f g : ℂ→(Fin d→ℂ)→ℂ} {U : Set (ParameterPoint d)}
    (ho : IsOpen U) (h : ∀ p∈U,f p.1 p.2=g p.1 p.2) (I : List (Fin d)) (j : ℕ)
    {p : ParameterPoint d} (hp : p∈U) :
    Collar.mixedDerivative I j f p.1 p.2=Collar.mixedDerivative I j g p.1 p.2 := by
  have aux (J : List (Fin d)) {w : ParameterPoint d} (hw : w∈U) :
      Collar.parameterDerivative J (f w.1) w.2=Collar.parameterDerivative J (g w.1) w.2 := by
    induction J generalizing w with
    | nil => exact h w hw
    | cons i J ih =>
      let u:=fun z : ℂ=>(w.1,Function.update w.2 i z)
      have hu : HasDerivAt u (parameterDirection i) (w.2 i) :=
        (hasDerivAt_const (w.2 i) w.1).prodMk (hasDerivAt_update w.2 i (w.2 i))
      have he : u (w.2 i)=w := by simp [u]
      have H : ∀ᶠ t in 𝓝 (w.2 i),u t∈U := hu.continuousAt.preimage_mem_nhds (he.symm ▸ ho.mem_nhds hw)
      exact Filter.EventuallyEq.deriv_eq (H.mono (fun t ht=>ih (w:=u t) ht))
  have hw : ∀ᶠ t : ℂ in 𝓝 p.1,(t,p.2)∈U := ((continuous_id.prodMk (continuous_const (y:=p.2))).continuousAt.preimage_mem_nhds
    (ho.mem_nhds hp))
  exact Filter.EventuallyEq.iteratedDeriv_eq j (hw.mono fun t ht=>aux I (w:=(t,p.2)) ht)

def particleTrace {d : ℕ} (F : Collar.Family d) (N : ℕ) (I : List (Fin d)) (j : ℕ)
    (p : ParameterPoint d) : ℂ :=
  match N with
  | 0 => 0
  | m+1 => ∑' a : ℤ,fullPowerJet F m a.natAbs I j p

def retainedTrace {d : ℕ} (F : Collar.Family d) (n : ℕ) (I : List (Fin d)) (j : ℕ)
    (p : ParameterPoint d) : ℂ :=
  ∑' N,if Collar.keep (Collar.physicalParity n) n N then particleTrace F N I j p else 0

theorem physical_interior_jets {d : ℕ} (F : Collar.Family d) (hF : Collar.Admissible F) :
    ∃ U : Set (ParameterPoint d),IsOpen U ∧ familyBase F⊆U ∧
      ∀ p∈U,0<p.1.im → p.1.im<1 → ∀ I : List (Fin d),∀ j : ℕ,
      (∀ m : ℕ,HasSum (fun a : ℤ=>fullPowerJet F m a.natAbs I j p)
        (Collar.mixedDerivative I j (Collar.coeff F (m+1)) p.1 p.2)) ∧
      ∀ n : ℕ,0<n → retainedTrace F n I j p=Collar.mixedDerivative I j (Collar.mixedTail F n) p.1 p.2 := by
  obtain ⟨U,hU,hbase,hhol,hB,hphysical,hm⟩:=normal_physical_powers F hF
  let V:=U∩{p : ParameterPoint d | 0<p.1.im ∧ p.1.im<1}
  have hi : Continuous (fun p : ParameterPoint d=>p.1.im) := continuous_im.comp continuous_fst
  have hV : IsOpen V := hU.inter ((isOpen_lt continuous_const hi).inter (isOpen_lt hi continuous_const))
  let f:=fun (m : ℕ) (p : ParameterPoint d)=>∑' a : ℤ,familyPower F m a.natAbs p
  have modes (m : ℕ) : locallyMajorized V (fun a : ℤ=>familyPower F m a.natAbs) := by
    intro x hx
    obtain ⟨r,hr,hball,W,_,_,t,ht,ht1,bd⟩:=hm x hx
    exact ⟨r,hr,hball,fun a : ℤ=>W m*t^a.natAbs,(ISO.two_sided_geometric_summable ht ht1).mul_left _,
      fun i w hw=>bd m i.natAbs w hw⟩
  have modes_hol (m : ℕ) (a : ℤ) : DifferentiableOn ℂ (familyPower F m a.natAbs) V :=
    (hhol m _).mono inter_subset_left
  have physical (m) (w) (hw : w∈V) : f m w=Collar.coeff F (m+1) w.1 w.2 := by
    have h := power_sum_physical m (neg:=F.negativeEndpoint) hw.2.1 (hB w hw.1).2
      (exp_chosenLog F.logSheet (slitPlane_ne_zero (hB w hw.1).1))
    exact (tsum_congr (fun a : ℤ=>hphysical m a.natAbs w hw.1)).trans h.tsum_eq
  have dfn (m) : DifferentiableOn ℂ (f m) V :=
    fun w hw=>(normal_series_fderiv hV (modes_hol m) (modes m) hw).1.differentiableWithinAt
  have jets (m) (I) (j) (x) (hx : x∈V) : HasSum (fun a : ℤ=>fullPowerJet F m a.natAbs I j x)
      (Collar.mixedDerivative I j (Collar.coeff F (m+1)) x.1 x.2) := by
    have h:=normal_mixed_series hV (modes_hol m) (modes m) I j hx
    rwa [eqOn_mixed_jet (f:=fun z η=>f m (z,η)) hV (physical m) I j hx] at h
  refine ⟨U,hU,hbase,?_⟩
  intro p hp him h1 I j
  have hpV : p∈V := ⟨hp,him,h1⟩
  refine ⟨fun m=>jets m I j p hpV,?_⟩
  intro n hn
  let use:=Collar.keep (Collar.physicalParity n) n
  let G : ℕ→ParameterPoint d→ℂ := fun N w=>if use N then Collar.coeff F N w.1 w.2 else 0
  have off : use 0=false := by simp [use,Collar.keep,show ¬n≤0 by omega]
  have Ghe (m) (hu : use (m+1)=true) : EqOn (G (m+1)) (f m) V :=
    fun w hw=>(ite_eq_left hu).trans (physical m w hw).symm
  have zeroG (N) (hu : use N=false) : G N=0 := by funext w; simp [G,hu]
  have holG (N) : DifferentiableOn ℂ (G N) V := by
    cases N with
    | zero=>rw [zeroG 0 off];exact differentiableOn_const 0
    | succ m=>
      cases hu : use (m+1) with
      | false=>rw [zeroG _ hu];exact differentiableOn_const 0
      | true=>exact (dfn m).congr (Ghe m hu)
  have normalG : locallyMajorized V G := by
    intro x hx
    obtain ⟨r,hr,hball,W,hW,hW0,t,ht,ht1,bd⟩:=hm x hx
    let v : ℝ:=∑' a : ℤ,t^a.natAbs
    let M : ℕ→ℝ := fun N=>match N with | 0=>0 | m+1=>W m*v
    have sumM : Summable M := (summable_nat_add_iff 1).mp (hW.mul_right v)
    have hm0 (m) : 0≤W m*v := mul_nonneg (hW0 m) (tsum_nonneg (fun _=>pow_nonneg ht _))
    refine ⟨r,hr,hball,M,sumM,?_⟩
    intro N w hw
    cases N with
    | zero=>simp [zeroG 0 off,M]
    | succ m=>
      cases hu : use (m+1) with
      | false=>simpa [zeroG _ hu,M] using hm0 m
      | true=>
        rw [Ghe m hu (hball hw)]
        exact tsum_of_norm_bounded ((ISO.two_sided_geometric_summable ht ht1).hasSum.mul_left (W m))
          (fun a=>bd m a.natAbs w hw)
  have h:=normal_mixed_series hV holG normalG I j hpV
  have hj (N) : Collar.mixedDerivative I j (fun z η=>G N (z,η)) p.1 p.2=
      (if use N then particleTrace F N I j p else 0) := by
    cases hu : use N with
    | false=>
      rw [zeroG N hu,ite_eq_right (by decide)]
      have aux (L : List (Fin d)) : Collar.parameterDerivative L (fun _=>0)=(fun _=>0) := by
        induction L with
        | nil=>rfl
        | cons i L ih=>funext η; simp [Collar.parameterDerivative,ih]
      simp [Collar.mixedDerivative,aux,iteratedDeriv_fun_const_zero]
    | true=>
      cases N with
      | zero=>simp [off] at hu
      | succ m=>
        have eqG : ∀ w∈V,G (m+1) w=Collar.coeff F (m+1) w.1 w.2 := fun _ _=>ite_eq_left hu
        exact (eqOn_mixed_jet hV eqG I j hpV).trans (jets m I j p hpV).tsum_eq.symm
  exact (tsum_congr (fun N=>(hj N).symm)).trans h.tsum_eq

end
end LinIsing.UISDC.Noncollinear

/- UISDCNoncollinearClosedCoefficients -/

/-! Closed-side normal convergence for each retained physical coefficient,
with constants uniform in both the order and all auxiliary coordinates. -/
namespace LinIsing.UISDC.Noncollinear
noncomputable section
open Set Filter Metric Complex BoundaryJets.Tails
open scoped BigOperators Topology

def symmetricPowerWeight (a : ℝ) (l : ℤ) : ℝ :=
  if l.natAbs=0 then 1 else (l.natAbs:ℝ)^(-a)

theorem symmetric_power_summable {a : ℝ} (ha : 1<a) : Summable (symmetricPowerWeight a) := by
  have H:=transfer_pseries_summable ha
  apply Summable.of_nat_of_neg_add_one
  · apply (summable_nat_add_iff 1).mp
    change Summable (fun n : ℕ=>symmetricPowerWeight a ((n+1:ℕ):ℤ))
    simpa only [symmetricPowerWeight,Int.natAbs_natCast,Nat.succ_ne_zero,ite_false] using H
  · simpa only [symmetricPowerWeight,Int.natAbs_neg,←Nat.cast_succ,Int.natAbs_natCast,
      Nat.succ_ne_zero,ite_false] using H

theorem rate_upper {c : ℝ} (hc : 0≤c) {m r j L : ℕ} (hL : 1≤L) (q : ℝ) (z : ℂ)
    (hy : 0≤z.im) :
    powerRate c m r L j q z≤(L:ℝ)^((j:ℝ)-transferExponent m (m+1)) := by
  have hn : 0<((m+r+1:ℕ):ℝ) := by positivity
  have hp : 1≤(L:ℝ) := by exact_mod_cast hL
  have he : Real.exp (-(c/2)*L*(((m+r+1:ℕ):ℝ)*z.im+
      Winding.windingDistance (-((m+r+1:ℕ):ℝ)*q)^2/((m+r+1:ℕ):ℝ)))≤1 := by
    apply Real.exp_le_one_iff.mpr
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (div_nonneg hc (by norm_num))) (Nat.cast_nonneg _))
      (add_nonneg (mul_nonneg hn.le hy) (div_nonneg (sq_nonneg _) hn.le))
  unfold powerRate
  exact (mul_le_of_le_one_right (Real.rpow_nonneg (Nat.cast_nonneg _) _) he).trans
    (Real.rpow_le_rpow_of_exponent_le hp (sub_le_sub_left (transferExponent_increases m r (m+1)) _))

theorem closed_coefficient_jets {d : ℕ} (F : Collar.Family d) (hF : Collar.Admissible F)
    {K : Set (Fin d→ℂ)} (hK : IsCompact K) (hKp : K⊆Collar.parameterSet F) :
    ∃ y>0,∃ κ>0,∀ m : ℕ,1≤m → ∀ j : ℕ,2*j<(m+1)^2-3 → ∀ I : List (Fin d),
    ∃ D>0,∃ C>0,∀ r : ℕ,
      ContinuousOn (particleTrace F (m+r+1) I j) (Collar.strip F.a F.b y ×ˢ K) ∧
      ∀ p∈Collar.strip F.a F.b y ×ˢ K,‖particleTrace F (m+r+1) I j p‖≤C*powerWeight D κ (m+r+1) := by
  obtain ⟨U,hU,_,y,hy,c,hc,κ,hκ,ρ,hρ,hp⟩:=collar_mixed_physical_powers F hF hK hKp
  refine ⟨y,hy,κ,hκ,?_⟩
  intro m hm j hj I
  obtain ⟨D,hD,hol,balls,bounds⟩:=hp m hm j
  let α:=transferExponent m (m+1)-(j:ℝ)
  have hα : 1<α := by
    have H:=transfer_exponent_lt_neg_one (show 2≤m+1 by omega) le_rfl hj
    rw [←transferExponent_minimum] at H
    dsimp only [α];linarith only [H]
  let B:=cauchyCost (mixedDirections j I).length ρ+cauchyCost I.length ρ
  have h0:=cauchyCost_pos (mixedDirections j I).length hρ
  have h1:=cauchyCost_pos I.length hρ
  have hB : 0<B := add_pos h0 h1
  let k:=symmetricPowerWeight α
  have hk:=symmetric_power_summable hα
  have k0 (i : ℤ) : 0≤k i := by unfold k symmetricPowerWeight;split_ifs <;> positivity
  have tsum0 : 0≤∑' a : ℤ,k a := tsum_nonneg k0
  refine ⟨D,hD,B*(1+∑' a : ℤ,k a),mul_pos hB (by linarith only [tsum0]),?_⟩
  intro r
  let W:=powerWeight D κ (m+r+1)
  have hW : 0≤W := by unfold W powerWeight;positivity
  have major (a : ℤ) (p) (ht : p∈Collar.strip F.a F.b y×ˢK) :
      ‖fullPowerJet F (m+r) a.natAbs I j p‖≤(B*W)*k a := by
    by_cases h : a.natAbs=0
    · simp only [h,k,symmetricPowerWeight,ite_true,mul_one]
      exact ((bounds I r).1 p ht).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right h1.le) hW)
    · have hL : 1≤a.natAbs := Nat.one_le_iff_ne_zero.mpr h
      have hb := (bounds I r).2 a.natAbs hL p ht
      have hs:=rate_upper (m:=m) (r:=r) (j:=j) hc.le hL (baseAngle F.negativeEndpoint) p.1 ht.1.2.1
      have he : -α=(j:ℝ)-transferExponent m (m+1) := by dsimp only [α];ring
      simp only [k,symmetricPowerWeight,ite_eq_right h,he]
      exact hb.trans (mul_le_mul (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left h0.le) hW)
        hs (by unfold powerRate;positivity) (mul_nonneg hB.le hW))
  have cont (a : ℤ) : ContinuousOn (fun p=>fullPowerJet F (m+r) a.natAbs I j p)
      (Collar.strip F.a F.b y ×ˢ K) := by
    let g:=familyPower F (m+r) a.natAbs
    let dirs:=mixedDirections j I
    have hcont:=(jets_holomorphic hU (hol r a.natAbs) dirs (mixed_direction_norm j I)).continuousOn
    have sub : Collar.strip F.a F.b y ×ˢ K⊆U :=
      fun p ht=>balls p ht (mem_closedBall_self hρ.le)
    exact (hcont.mono sub).congr (fun p ht=>(mixed_jet_holomorphic hU (hol r _) (sub ht) I j).symm)
  refine ⟨continuousOn_tsum cont (hk.mul_left (B*W)) major,?_⟩
  intro p ht
  have bound:=tsum_of_norm_bounded (hk.hasSum.mul_left (B*W)) (fun a=>major a p ht)
  change ‖∑' a : ℤ,fullPowerJet F (m+r) a.natAbs I j p‖≤_
  apply bound.trans
  change B*W*(∑' a : ℤ,k a)≤B*(1+∑' a : ℤ,k a)*W
  linarith only [mul_nonneg hB.le hW]

theorem absorb_fixed_power {D κ : ℝ} (hd : 0<D) (hk : 0<κ) (N : ℕ) :
    powerWeight D κ N≤Real.exp ((Real.log D)^2/(2*κ))*
      (1/(N.factorial:ℝ)*Real.exp (-(κ/2)*(N:ℝ)^2)) := by
  have hl : (N:ℝ)*Real.log D-κ*(N:ℝ)^2≤(Real.log D)^2/(2*κ)-(κ/2)*(N:ℝ)^2 := by
    apply (le_of_mul_le_mul_left _ (by positivity : 0<2*κ))
    field_simp [hk.ne']
    nlinarith only [sq_nonneg (κ*(N:ℝ)-Real.log D)]
  have HP : D^N=Real.exp ((N:ℝ)*Real.log D) := by rw [Real.exp_nat_mul,Real.exp_log hd]
  unfold powerWeight
  rw [HP,div_eq_mul_inv,one_div]
  calc _=(N.factorial:ℝ)⁻¹*Real.exp ((N:ℝ)*Real.log D-κ*(N:ℝ)^2) := by rw [sub_eq_add_neg,Real.exp_add];ring
       _≤(N.factorial:ℝ)⁻¹*Real.exp ((Real.log D)^2/(2*κ)-(κ/2)*(N:ℝ)^2) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hl) (by positivity)
       _=_ := by rw [sub_eq_add_neg,Real.exp_add];ring

end
end LinIsing.UISDC.Noncollinear

/- UISDCNoncollinearTailSeries -/

/-! Continuous boundary values for the actual coefficient jets and compact
uniform convergence over the original particle index, with its parity mask
and factorial. The thermal radius also covers interval endpoints. -/
namespace LinIsing.UISDC.Noncollinear
noncomputable section
open Set Metric Filter Complex
open scoped Topology BigOperators

theorem summable_power_weight {D κ : ℝ} (hD : 0≤D) (hκ : 0≤κ) :
    Summable (powerWeight D κ) := by
  apply (Real.summable_pow_div_factorial D).of_nonneg_of_le
  · intro n;unfold powerWeight;positivity
  · intro n
    exact mul_le_of_le_one_right (div_nonneg (pow_nonneg hD _) (Nat.cast_nonneg _))
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hκ) (sq_nonneg _)))

theorem selected_series {d : ℕ} {F : Collar.Family d} {y : ℝ} {K : Set (Fin d→ℂ)}
    {n j : ℕ} {I : List (Fin d)} {D κ C : ℝ} (hD : 0≤D) (hκ : 0≤κ) (hC : 0≤C)
    (cj : ∀ N≥n,ContinuousOn (particleTrace F N I j) (Collar.strip F.a F.b y×ˢK))
    (bd : ∀ N≥n,∀ p∈Collar.strip F.a F.b y×ˢK,
      ‖particleTrace F N I j p‖≤C*powerWeight D κ N) :
    ContinuousOn (retainedTrace F n I j) (Collar.strip F.a F.b y×ˢK) ∧
    Collar.uniformSeries (fun N p=>if Collar.keep (Collar.physicalParity n) n N then
      particleTrace F N I j p else 0) (retainedTrace F n I j) (Collar.strip F.a F.b y×ˢK) := by
  let use:=Collar.keep (Collar.physicalParity n) n
  let f:=fun N (p : ParameterPoint d)=>if use N then particleTrace F N I j p else 0
  have hU (N) (h : use N=true) : n≤N := by
    by_contra! h'
    simp [use,Collar.keep,Nat.not_le_of_gt h'] at h
  let M:=fun N=>C*powerWeight D κ N
  have hs : Summable M := (summable_power_weight hD hκ).mul_left C
  have bound (N) (p) (hp : p∈Collar.strip F.a F.b y×ˢK) : ‖f N p‖≤M N := by
    by_cases h : use N=true
    · exact (by simpa only [f,ite_eq_left h,M] using bd N (hU N h) p hp)
    · simp only [f,ite_eq_right h,norm_zero,M]
      exact mul_nonneg hC (by unfold powerWeight;positivity)
  have cont (N) : ContinuousOn (f N) (Collar.strip F.a F.b y×ˢK) := by
    by_cases h : use N=true
    · simpa only [f,ite_eq_left h] using cj N (hU N h)
    · simp only [f,ite_eq_right h];exact continuousOn_const
  exact ⟨continuousOn_tsum cont hs bound,
    fun p hp=>(hs.of_norm_bounded (fun N=>bound N p hp)).hasSum,tendstoUniformlyOn_tsum_nat hs bound⟩

theorem physical_tail_series {d : ℕ} (F : Collar.Family d) (hF : Collar.Admissible F)
    {K : Set (Fin d→ℂ)} (hK : IsCompact K) (hKP : K⊆Collar.parameterSet F)
    {m J : ℕ} (hm : 2≤m) (hj : 2*J<(m+2)^2-3) :
    ∃ y>0,∃ κ>0,
    (∀ I : List (Fin d),∃ C>0,∀ N≥m+2,∀ j≤J,
      ContinuousOn (particleTrace F N I j) (Collar.strip F.a F.b y×ˢ K) ∧
      EqOn (particleTrace F N I j) (fun p=>Collar.mixedDerivative I j (Collar.coeff F N) p.1 p.2)
        (Collar.inside F.a F.b y×ˢK) ∧
      ∀ p∈Collar.strip F.a F.b y×ˢ K,‖particleTrace F N I j p‖≤
        C*(N:ℝ)^J/(N.factorial:ℝ)*Real.exp (-κ*(N:ℝ)^2+1*N*Real.log (N+1))) ∧
    ∀ I : List (Fin d),∀ j≤J,ContinuousOn (retainedTrace F (m+2) I j) (Collar.strip F.a F.b y×ˢK) ∧
      EqOn (retainedTrace F (m+2) I j) (fun p=>Collar.mixedDerivative I j (Collar.mixedTail F (m+2)) p.1 p.2)
        (Collar.inside F.a F.b y×ˢK) ∧
      Collar.uniformSeries (fun N p=>if Collar.keep (Collar.physicalParity m) (m+2) N then
        particleTrace F N I j p else 0) (retainedTrace F (m+2) I j) (Collar.strip F.a F.b y×ˢK) := by
  obtain ⟨v,hv,k,hk,hclosed⟩:=closed_coefficient_jets F hF hK hKP
  obtain ⟨U,hU,hbase,interior⟩:=physical_interior_jets F hF
  obtain ⟨r,hr,hr1,sub⟩:=common_thermal_rectangle hF hU hbase
  let y:=min v (r/2)
  have hy : 0<y := lt_min hv (half_pos hr)
  have ys : Collar.strip F.a F.b y⊆Collar.strip F.a F.b v :=
    fun z hz=>⟨hz.1,hz.2.1,hz.2.2.trans (min_le_left _ _)⟩
  have localU {p : ParameterPoint d} (hp : p∈Collar.inside F.a F.b y×ˢK) : p∈U ∧ p.1.im<1 := by
    have b:=hp.1.1
    have hy' : y≤r/2 := min_le_right _ _
    refine ⟨sub p.2 (subset_closure (hKP hp.2)) p.1 ?_ p.1 (mem_closedBall_self hr.le),?_⟩
    · exact ⟨⟨by linarith only [b.1.1,hr],by linarith only [b.1.2,hr]⟩,
        b.2.1,by linarith only [hy',b.2.2,hr]⟩
    · linarith only [hy',b.2.2,hr1]
  have subS : Collar.strip F.a F.b y×ˢK⊆Collar.strip F.a F.b v×ˢK := fun p hp=>⟨ys hp.1,hp.2⟩
  have get (I : List (Fin d)) (j : Fin (J+1)) : ∃ D>0,∃ C>0,∀ N≥m+2,
      ContinuousOn (particleTrace F N I j) (Collar.strip F.a F.b y×ˢK) ∧
      ∀ p∈Collar.strip F.a F.b y×ˢK,‖particleTrace F N I j p‖≤C*powerWeight D k N := by
    have hJ : 2*(j:ℕ)<(m+1+1)^2-3 := by change 2*(j:ℕ)<(m+2)^2-3;omega
    obtain ⟨D,hD,C,hC,h⟩:=hclosed (m+1) (by omega) j hJ I
    refine ⟨D,hD,C,hC,?_⟩
    intro N hN
    have e : m+1+(N-(m+2))+1=N := by omega
    have H:=h (N-(m+2))
    rw [e] at H
    exact ⟨H.1.mono subS,fun p hp=>H.2 p (subS hp)⟩
  have ppar : Collar.physicalParity (m+2)=Collar.physicalParity m := by
    unfold Collar.physicalParity
    rw [show (m+2)%2=m%2 by omega]
  refine ⟨y,hy,k/2,half_pos hk,?_,?_⟩
  · intro I
    choose D hD C hC H using get I
    let T:=fun j : Fin (J+1)=>C j*Real.exp ((Real.log (D j))^2/(2*k))
    have hT (j) : 0≤T j := mul_nonneg (hC j).le (Real.exp_pos _).le
    let A:=1+∑ j,T j
    have hA : 0<A := add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg (fun j _=>hT j))
    refine ⟨A,hA,?_⟩
    intro N hN j hj'
    let l : Fin (J+1):=⟨j,by omega⟩
    have fact (p) (hp : p∈Collar.inside F.a F.b y×ˢK) :
        particleTrace F N I j p=Collar.mixedDerivative I j (Collar.coeff F N) p.1 p.2 := by
      obtain ⟨n,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega : N≠0)
      exact ((interior p (localU hp).1 hp.1.2 (localU hp).2 I j).1 n).tsum_eq
    refine ⟨(H l N hN).1,fact,?_⟩
    intro p hp
    have b:=((H l N hN).2 p hp).trans (mul_le_mul_of_nonneg_left (absorb_fixed_power (hD l) hk N) (hC l).le)
    have hu : T l≤A := (Finset.single_le_sum (fun j _=>hT j) (Finset.mem_univ l)).trans (le_add_of_nonneg_left zero_le_one)
    have hn : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
    have hpow : 1≤(N:ℝ)^J := one_le_pow₀ hn
    have he : Real.exp (-(k/2)*(N:ℝ)^2)≤Real.exp (-(k/2)*(N:ℝ)^2+1*N*Real.log (N+1)) :=
      Real.exp_le_exp.mpr (le_add_of_nonneg_right (mul_nonneg (by positivity) (Real.log_nonneg (by linarith only [hn]))))
    apply b.trans
    change C l*(Real.exp _*(1/(N.factorial:ℝ)*Real.exp _))≤_
    calc _=T l*1/(N.factorial:ℝ)*Real.exp (-(k/2)*(N:ℝ)^2) := by dsimp only [T];ring
         _≤_ := mul_le_mul (div_le_div_of_nonneg_right (mul_le_mul hu hpow zero_le_one hA.le)
           (Nat.cast_nonneg N.factorial)) he (Real.exp_pos _).le (by positivity)
  · intro I j hJ
    let l : Fin (J+1):=⟨j,by omega⟩
    obtain ⟨D,hD,C,hC,H⟩:=get I l
    have H':=selected_series (n:=m+2) (j:=j) hD.le hk.le hC.le
      (fun N hN=>(H N hN).1) (fun N hN=>(H N hN).2)
    rw [ppar] at H'
    exact ⟨H'.1,fun p hp=>(interior p (localU hp).1 hp.1.2 (localU hp).2 I j).2 (m+2) (by omega),H'.2⟩

end
end LinIsing.UISDC.Noncollinear

