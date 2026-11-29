import IsingCommon.UISDCConjugateAngular
import IsingCommon.UISDCLocalUniformJetBound

/-! Original opposite-side angular coefficients, compact upper bound and prescribed complex model for §9. The underlying angular proof was developed this round in R3/ReflectedAngularFamily.lean. -/
namespace LinIsing.UISDC.Orientation
noncomputable section
open Set Filter Complex MeasureTheory Negative Angular
open scoped Topology ComplexConjugate
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

theorem reflected_parameter {d : ℕ} (F : Family d) (η : Fin d→ℂ) :
    η∈parameterSet (reflectedNegative F) ↔ star η∈parameterSet F := by
  have hdist (i) : dist (η i) ((reflectedNegative F).center i)=dist ((star η) i) (F.center i) := by
    change dist (η i) (conj (F.center i))=dist (conj (η i)) (F.center i)
    rw [←Complex.dist_conj_conj (η i) (conj (F.center i)),conj_conj]
  simp only [parameterSet,Set.mem_pi,Set.mem_univ,true_implies,Metric.mem_ball,hdist]
  rfl

theorem reflected_admissible {d : ℕ} (F : Family d) (H : lowerNegativeAdmissible F) : Admissible (reflectedNegative F) := by
  obtain ⟨hp,ho,hn,hn',hc,hr,hpR,hd,hb,β,hβ,hi⟩:=H
  refine ⟨hp,ho,hn,hn',hc,hr,hpR,?_,?_,β,hβ,?_⟩
  · intro z hz
    have p : star z∈(Metric.ball (0:ℂ) F.radius) ×ˢ parameterSet F := by
      refine ⟨?_,(reflected_parameter F z.2).mp hz.2⟩
      change conj z.1∈Metric.ball 0 F.radius
      simpa only [reflectedNegative,Metric.mem_ball,dist_zero_right,norm_conj] using hz.1
    have u : IsOpen ((Metric.ball (0:ℂ) F.radius) ×ˢ parameterSet F):=Metric.isOpen_ball.prod (parameterSet_isOpen F)
    have h:=(hd.differentiableAt (u.mem_nhds p)).star_star
    change DifferentiableWithinAt ℂ (star∘(fun w : ℂ×(Fin d→ℂ)=>F.chart w.1 w.2)∘star) _ z
    simpa only [star_star] using h.differentiableWithinAt
  · obtain ⟨C,hC⟩:=hb
    refine ⟨C,fun t ht η hη=>?_⟩
    change ‖conj (F.chart (conj t) (star η))‖≤C
    rw [norm_conj]
    exact hC _ (by simpa only [reflectedNegative,Metric.mem_ball,dist_zero_right,norm_conj] using ht) _ ((reflected_parameter F η).mp hη)
  · intro η hη
    change (conj (F.chart (conj 0) (star η))).im≤ -β
    simp only [map_zero,conj_im,neg_le_neg_iff]
    exact hi _ ((reflected_parameter F η).mp hη)

theorem raw_coefficient_reflect {s : ℕ} (G : Family s) (η : Fin s→ℂ) (n : ℕ) {t : ℂ}
    (hb : 0<(G.chart t η).im) (hin : (G.chart t η*t).im<0) :
    negativeCoefficient n (phase G) (fun u=>G.chart u η) (fun u=>chosenLog G.logSheet (G.chart u η)) t=
    conj (negativeCoefficient n (phase (reflectedNegative G)) (fun u=>(reflectedNegative G).chart u (star η))
      (fun u=>chosenLog (reflectedNegative G).logSheet ((reflectedNegative G).chart u (star η))) (conj t)) := by
  let B:=G.chart t η
  let W:=fun q:ℝ=>((Real.cos (phase G):ℂ)+B*t)+B*(-1-(Real.cos q:ℂ))
  have him (q : ℝ) : (W q).im<0 := by
    change (((Real.cos (phase G):ℂ)+B*t)+B*(-1-(Real.cos q:ℂ))).im<0
    rw [add_im,add_im,ofReal_im,zero_add]
    have eqim : (B*(-1-(Real.cos q:ℂ))).im=B.im*(-1-Real.cos q) := by
      simp only [mul_im,sub_im,neg_im,one_im,ofReal_im,neg_zero,sub_zero,mul_zero,sub_re,neg_re,one_re,ofReal_re,zero_add]
    rw [eqim]
    exact add_neg_of_neg_of_nonpos hin (mul_nonpos_of_nonneg_of_nonpos (show 0≤B.im from hb.le) (sub_nonpos.mpr (Real.neg_one_le_cos q)))
  have wu (q : ℝ) : 0<(conj (W q)).im:=by rw [conj_im];exact neg_pos.mpr (him q)
  have H:=coefficient_upper_conjugated n (chosenLog (-(G.logSheet)) (conj B)) (fun q=>conj (W q)) wu
  have hl : chosenLog (-G.logSheet) (conj B)=conj (chosenLog G.logSheet B) := reflected_log _ (show B.im≠0 from ne_of_gt hb)
  rw [hl] at H
  simp only [conj_conj] at H
  change coefficient n false (chosenLog G.logSheet B) W=_
  rw [H]
  apply congrArg conj
  unfold negativeCoefficient noncollinearCoefficient
  congr 1
  · simp [reflectedNegative,reflected_log G.logSheet (ne_of_gt hb),B]
  · funext q
    have hchart : (reflectedNegative G).chart (conj t) (star η)=conj B := by simp [reflectedNegative,B]
    change conj (W q)=((Real.cos (phase G):ℂ)+(reflectedNegative G).chart (conj t) (star η)*conj t)+
      (reflectedNegative G).chart (conj t) (star η)*(-1-(Real.cos q:ℂ))
    rw [hchart]
    change conj (((Real.cos (phase G):ℂ)+B*t)+B*(-1-(Real.cos q:ℂ)))=
      ((Real.cos (phase G):ℂ)+conj B*conj t)+conj B*(-1-(Real.cos q:ℂ))
    simp only [map_add,map_mul,map_sub,map_neg,map_one,conj_ofReal]

theorem raw_full_reflect {s : ℕ} (G : Family s) (η : Fin s→ℂ) {t : ℂ}
    (hb : 0<(G.chart t η).im) (hin : (G.chart t η*t).im<0) :
    full G η t=conj (full (reflectedNegative G) (star η) (conj t)) := by
  unfold full negativeComplete
  rw [Complex.conj_tsum]
  exact tsum_congr fun k=>raw_coefficient_reflect G η (2*k+1) hb hin

theorem lower_chart_at {s : ℕ} (G : Family s) (H : lowerNegativeAdmissible G)
    {η : Fin s→ℂ} (hη : η∈parameterSet G) {t : ℂ} (ht : t∈Metric.ball 0 G.radius) :
    DifferentiableAt ℂ (fun z=>G.chart z η) t := by
  obtain ⟨_,_,_,_,_,_,_,hd,_⟩:=H
  have op : IsOpen ((Metric.ball (0:ℂ) G.radius) ×ˢ parameterSet G):=Metric.isOpen_ball.prod (parameterSet_isOpen G)
  exact (hd.differentiableAt (op.mem_nhds ⟨ht,hη⟩)).comp t (differentiableAt_id.prodMk (differentiableAt_const η))

/-- The actual lower-side integral and the reflectedNegative admissible integral agree as
complex germs at every sufficiently small inward point, so every complex jet
is transported there. A radial equality of values alone is insufficient here. -/
theorem lower_inward_germ {s : ℕ} (G : Family s) (H : lowerNegativeAdmissible G)
    {η : Fin s→ℂ} (hη : η∈parameterSet G) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, full G η=ᶠ[𝓝 (-(ε:ℂ))] (conj∘full (reflectedNegative G) (star η)∘conj) := by
  have Hcopy:=H
  obtain ⟨_,_,_,_,_,hr,_,_,_,β,hβ,hi⟩:=Hcopy
  have hcont : ∀ᶠ t in 𝓝 (0:ℂ),ContinuousAt (fun z=>G.chart z η) t :=
    Filter.eventually_of_mem (Metric.ball_mem_nhds _ hr) fun t ht=>(lower_chart_at G H hη ht).continuousAt
  have hb₀ : 0<(G.chart 0 η).im:=lt_of_lt_of_le hβ (hi _ hη)
  have hb : ∀ᶠ t in 𝓝 (0:ℂ),0<(G.chart t η).im :=
    continuous_im.continuousAt.comp ((lower_chart_at G H hη (Metric.mem_ball_self hr)).continuousAt) |>.eventually (Ioi_mem_nhds hb₀)
  have tr : Tendsto (fun ε:ℝ=> -(ε:ℂ)) (𝓝[>] (0:ℝ)) (𝓝 (0:ℂ)) := by
    have hc : ContinuousAt (fun ε : ℝ=> -(ε:ℂ)) 0:=by fun_prop
    simpa using hc.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  filter_upwards [tr.eventually hb,tr.eventually hcont,self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with ε hB hC he
  have hi' : (G.chart (-(ε:ℂ)) η*(-(ε:ℂ))).im<0 := by
    rw [mul_neg,neg_im,mul_im,ofReal_im,ofReal_re,mul_zero,zero_add]
    exact neg_lt_zero.mpr (mul_pos hB he)
  have nb : ∀ᶠ t in 𝓝 (-(ε:ℂ)),0<(G.chart t η).im :=
    (continuous_im.continuousAt.comp hC).eventually (Ioi_mem_nhds hB)
  have ni : ∀ᶠ t in 𝓝 (-(ε:ℂ)),(G.chart t η*t).im<0 :=
    (continuous_im.continuousAt.comp (hC.mul continuousAt_id)).eventually (Iio_mem_nhds hi')
  filter_upwards [nb,ni] with t ht hit
  exact raw_full_reflect G η ht hit

theorem lower_actual_jets {s : ℕ} (G : Family s) (H : lowerNegativeAdmissible G)
    {η : Fin s→ℂ} (hη : η∈parameterSet G) (j : ℕ) :
    Tendsto (jetAtRadius G η j) (𝓝[>] (0:ℝ)) (𝓝 (conj (boundaryJet (reflectedNegative G) (star η) j))) ∧
    boundaryJet G η j=conj (boundaryJet (reflectedNegative G) (star η) j) := by
  have hη' : star η∈parameterSet (reflectedNegative G) := (reflected_parameter G _).mpr (by simpa only [star_star] using hη)
  have hi:=(physical_same_sequence s (reflectedNegative G) (reflected_admissible G H) _ hη').1 j
  have he : jetAtRadius G η j=ᶠ[𝓝[>] (0:ℝ)] (conj∘jetAtRadius (reflectedNegative G) (star η) j) := by
    filter_upwards [lower_inward_germ G H hη] with ε het
    change iteratedDeriv j (full G η) (-(ε:ℂ))/(j.factorial:ℂ)=conj (iteratedDeriv j (full (reflectedNegative G) (star η)) (-(ε:ℂ))/(j.factorial:ℂ))
    rw [het.iteratedDeriv_eq j,ISO.iterated_conjugated,map_div₀]
    simp only [Function.comp_apply,map_neg,conj_ofReal,map_natCast]
  have H':=((continuous_conj.tendsto _).comp hi).congr' he.symm
  exact ⟨H',H'.limUnder_eq⟩

/-- The centering constant of the selected indices is the expression in the
original member, including its own absolute boundary value and phase. -/
theorem reflected_center_constant {s : ℕ} (G : Family s) (η : Fin s→ℂ) :
    centerConstant (reflectedNegative G) (star η)=centerConstant G η := by
  simp [centerConstant,reflectedNegative,phase]

theorem lower_compact_indicator {s : ℕ} (G : Family s) (hG : lowerNegativeAdmissible G)
    {K : Set (Fin s→ℂ)} (hK : IsCompact K) (hsub : K⊆parameterSet G) :
    (∀ ε>(0:ℝ),∀ᶠ j in atTop,∀ η∈K,‖boundaryJet G η j‖≤Real.exp (upperLogScale j+ε*(j:ℝ))) ∧
    ∀ η∈K,indicator (boundaryJet G η)=indicatorConstant := by
  have hη {η : Fin s→ℂ} (hm : η∈K) : star η∈parameterSet (reflectedNegative G) :=
    (reflected_parameter G _).mpr (by simpa only [star_star] using hsub hm)
  have hS : star '' K⊆parameterSet (reflectedNegative G) := fun _ hx=>by
    obtain ⟨η,hm,rfl⟩:=hx
    exact hη hm
  have H:=physical_negative_indicator s (reflectedNegative G) (reflected_admissible G hG) (star '' K)
    (hK.image continuous_star) hS
  constructor
  · intro ε hε
    filter_upwards [H.2.1 ε hε] with j hj
    intro η hm
    rw [(lower_actual_jets G hG (hsub hm) j).2,norm_conj]
    exact hj (star η) ⟨η,hm,rfl⟩
  · intro η hm
    have hi:=(H.2.2 (star η) ⟨η,hm,rfl⟩).1
    rw [←hi]
    have alljets (j) := (lower_actual_jets G hG (hsub hm) j).2
    simp only [Negative.indicator,alljets,norm_conj]

/-- All lower-family raw boundary coefficients have their named signed asymptotic
on the same index selected at every sufficiently large odd multiple of den. -/
theorem lower_prescribed_family {s : ℕ} (G : Family s) (hG : lowerNegativeAdmissible G)
    {η : Fin s→ℂ} (hη : η∈parameterSet G) :
    let F:=reflectedNegative G
    let v:=star η
    let M:=fun n j=>conj (model F v n j)
    let n:=resonantParticle G.denominator
    let c:=centerConstant G η
    (∀ j,Tendsto (jetAtRadius G η j) (𝓝[>] (0:ℝ)) (𝓝 (boundaryJet G η j))) ∧
    indicator (boundaryJet G η)=indicatorConstant ∧
    ∃ J : ℕ→ℕ,∃ r : ℕ→ℝ,∃ δ : ℝ,0<δ ∧ δ<1/8 ∧ Tendsto J atTop atTop ∧
      (∀ᶠ k in atTop,slope c (n k) (r k)=0 ∧ |(J k:ℝ)-r k|≤1/2 ∧ middle δ (n k) (J k)) ∧
      Tendsto (fun k=>(J k:ℝ)/(n k:ℝ)^2-Real.log (n k)-Real.log (Real.log (n k))/2+c) atTop (𝓝 0) ∧
      (∃ d>(0:ℝ),∃ C : ℝ,∀ᶠ k in atTop,∀ m : ℕ,Odd m → G.denominator∣m → middle δ m (J k) →
        Real.log ‖M m (J k)‖-Real.log ‖M (n k) (J k)‖ ≤
          -d*((m:ℝ)-(n k:ℝ))^2*Real.log (J k)+C*|(m:ℝ)-(n k:ℝ)|) ∧
      Tendsto (fun k=>otherMiddleMass F v δ (n k) (J k)/‖M (n k) (J k)‖) atTop (𝓝 0) ∧
      Tendsto (fun k=>boundaryJet G η (J k)/M (n k) (J k)) atTop (𝓝 1) ∧
      Tendsto (fun k=>weight (J k)*‖boundaryJet G η (J k)‖^(1/(J k:ℝ))) atTop (𝓝 indicatorConstant) := by
  intro F v M n c
  have hm : v∈parameterSet F := (reflected_parameter G _).mpr (by simpa only [v,star_star] using hη)
  have jets (j) := lower_actual_jets G hG hη j
  obtain ⟨J,r,δ,hd,hδ,hJ,hr,hexp,hgap,hmass,hratio,hroot⟩ :=
    (physical_same_sequence s F (reflected_admissible G hG) v hm).2
  have hdg : F.denominator=G.denominator:=rfl
  rw [hdg] at hr hexp hgap hmass hratio
  have hcg : centerConstant F v=c := reflected_center_constant G η
  rw [hcg] at hr hexp
  refine ⟨fun j=>(jets j).2.symm ▸ (jets j).1,?_,J,r,δ,hd,hδ,hJ,hr,hexp,?_,?_,?_,?_⟩
  · exact (lower_compact_indicator G hG isCompact_singleton (singleton_subset_iff.mpr hη)).2 η (mem_singleton _)
  · simpa only [M,n,logModel,norm_conj] using hgap
  · simpa only [M,n,norm_conj] using hmass
  · simpa only [M,n,v,F,(jets _).2,Function.comp_def,map_div₀,map_one] using (continuous_conj.tendsto (1:ℂ)).comp hratio
  · simpa only [M,n,v,F,(jets _).2,norm_conj] using hroot


end
end LinIsing.UISDC.Orientation
