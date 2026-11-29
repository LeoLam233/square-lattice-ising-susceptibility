import IsingCommon.UISDCLocalA4PolarMeasure

/-! Original-route support for the local collision period. The declaration-level source ranges and roles are recorded in a4-reuse-declarations.tsv. -/

namespace BoundaryJets.Appendix
noncomputable section
open Complex Filter Set Metric MeasureTheory
open IsingBulk.AnisoF002.NegativeHT.Angular
open scoped Topology Pointwise
set_option backward.isDefEq.respectTransparency false

def angularAntipode (d : ℕ) : AngularSphere d ≃ₜ AngularSphere d where
  toFun theta := ⟨-theta.val,by simpa only [mem_sphere,dist_zero_right,norm_neg] using theta.property⟩
  invFun theta := ⟨-theta.val,by simpa only [mem_sphere,dist_zero_right,norm_neg] using theta.property⟩
  left_inv theta := by apply Subtype.ext;exact neg_neg _
  right_inv theta := by apply Subtype.ext;exact neg_neg _
  continuous_toFun := continuous_subtype_val.neg.subtype_mk _
  continuous_invFun := continuous_subtype_val.neg.subtype_mk _

@[simp] theorem angularAntipode_twice (d : ℕ) (theta : AngularSphere d) :
    angularAntipode d (angularAntipode d theta)=theta := by
  apply Subtype.ext
  exact neg_neg _

theorem independentMeasure_map_neg (d : ℕ) :
    Measure.map Neg.neg (independentMeasure d)=independentMeasure d := by
  have hc : Measurable (independentChart d) :=
    (independentChart d).toContinuousLinearEquiv.continuous.measurable
  rw [independentMeasure,Measure.map_map measurable_neg hc]
  have he : (fun x : Fin d → ℝ => -independentChart d x)=
      fun x => independentChart d (-x) := by
    funext x
    exact (map_neg (independentChart d) x).symm
  change Measure.map (fun x : Fin d → ℝ => -independentChart d x) volume = _
  rw [he]
  change Measure.map (independentChart d ∘ Neg.neg) volume = _
  rw [← Measure.map_map hc measurable_neg,Measure.map_neg_eq_self]

theorem angularSurface_antipode (d : ℕ) :
    MeasurePreserving (angularAntipode d) (angularSurface d) (angularSurface d) := by
  refine ⟨(angularAntipode d).continuous.measurable,?_⟩
  ext s hs
  rw [(angularAntipode d).measurableEmbedding.map_apply,angularSurface,
    Measure.toSphere_apply' _ ((angularAntipode d).continuous.measurable hs),
    Measure.toSphere_apply' _ hs]
  have hcone : (Ioo (0 : ℝ) 1 • (Subtype.val '' ((angularAntipode d) ⁻¹' s))) =
      Neg.neg ⁻¹' (Ioo (0 : ℝ) 1 • (Subtype.val '' s)) := by
    ext v
    simp only [mem_preimage,← image2_smul,mem_image2,mem_image]
    constructor
    · rintro ⟨t,ht,w,⟨theta,htheta,rfl⟩,he⟩
      refine ⟨t,ht,-theta.val,⟨angularAntipode d theta,htheta,rfl⟩,?_⟩
      simpa only [smul_neg] using congrArg Neg.neg he
    · rintro ⟨t,ht,w,⟨theta,htheta,rfl⟩,he⟩
      refine ⟨t,ht,-theta.val,⟨angularAntipode d theta,?_,rfl⟩,?_⟩
      · simpa only [angularAntipode_twice] using htheta
      · simpa only [smul_neg,neg_neg] using congrArg Neg.neg he
  rw [hcone]
  congr 1
  let : (independentMeasure d).IsNegInvariant := ⟨independentMeasure_map_neg d⟩
  exact Measure.measure_preimage_neg (independentMeasure d) _

theorem angularWeight_antipode (d : ℕ) (theta : AngularSphere d) :
    angularWeight (angularAntipode d theta)=angularWeight theta := by
  change planeVandermonde (-theta.val)=planeVandermonde theta.val
  simpa only [neg_one_smul,pow_mul,neg_one_sq,one_pow,one_mul] using
    planeVandermonde_scaling theta.val (-1)

theorem angularWeighted_antipode (d : ℕ) :
    MeasurePreserving (angularAntipode d) (angularWeighted d) (angularWeighted d) := by
  refine ⟨(angularAntipode d).continuous.measurable,?_⟩
  have hh := measurableEquiv_map_withDensity_comp (angularAntipode d).toMeasurableEquiv
    (angularSurface d) (fun theta : AngularSphere d => ENNReal.ofReal (angularWeight theta))
    (continuous_angularWeight d).measurable.ennreal_ofReal
  have he : (fun theta : AngularSphere d => ENNReal.ofReal
      (angularWeight ((angularAntipode d).toMeasurableEquiv theta))) =
      fun theta => ENNReal.ofReal (angularWeight theta) := by
    funext theta
    exact congrArg ENNReal.ofReal (angularWeight_antipode d theta)
  rw [he] at hh
  change Measure.map (angularAntipode d)
    ((angularSurface d).withDensity (fun theta => ENNReal.ofReal (angularWeight theta))) =
    (Measure.map (angularAntipode d) (angularSurface d)).withDensity
      (fun theta => ENNReal.ofReal (angularWeight theta)) at hh
  rw [(angularSurface_antipode d).map_eq] at hh
  exact hh

theorem angularLaw_antipode (d : ℕ) :
    MeasurePreserving (angularAntipode d) (angularLaw d) (angularLaw d) := by
  refine ⟨(angularAntipode d).continuous.measurable,?_⟩
  rw [angularLaw,Measure.map_smul _ (angularAntipode d).continuous.measurable.aemeasurable,
    (angularWeighted_antipode d).map_eq]

end
end BoundaryJets.Appendix


namespace IsingBulk.AnisoF002.RegularTail.C03
noncomputable section
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

noncomputable def parameterJet : ℕ → (ℂ × E → ℂ) → ℂ × E → ℂ
  | 0, f => f
  | n + 1, f => fun p => fderiv ℂ (parameterJet n f) p ((1 : ℂ), (0 : E))

theorem parameterJet_analyticAt {f : ℂ × E → ℂ} {p : ℂ × E}
    (hf : AnalyticAt ℂ f p) (n : ℕ) : AnalyticAt ℂ (parameterJet n f) p := by
  induction n with
  | zero => exact hf
  | succ n ih =>
    exact ((ContinuousLinearMap.apply ℂ ℂ ((1 : ℂ), (0 : E))).analyticAt _).comp
      (f := fderiv ℂ (parameterJet n f)) ih.fderiv

theorem parameter_first_deriv_eq {f : ℂ × E → ℂ} {p : ℂ × E}
    (hf : AnalyticAt ℂ f p) :
    fderiv ℂ f p ((1 : ℂ), (0 : E)) = deriv (fun u : ℂ => f (u, p.2)) p.1 := by
  have hm : HasDerivAt (fun u : ℂ => (u, p.2)) ((1 : ℂ), (0 : E)) p.1 :=
    (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
  exact (hf.differentiableAt.hasFDerivAt.comp_hasDerivAt p.1 hm).deriv.symm

theorem parameterJet_eq_iteratedDeriv {f : ℂ × E → ℂ} {p : ℂ × E}
    (hf : AnalyticAt ℂ f p) (n : ℕ) :
    parameterJet n f p = iteratedDeriv n (fun u : ℂ => f (u, p.2)) p.1 := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    have hm : ContinuousAt (fun u : ℂ => (u, p.2)) p.1 := by fun_prop
    have hnear : ∀ᶠ u : ℂ in 𝓝 p.1, AnalyticAt ℂ f (u, p.2) :=
      hm.eventually hf.eventually_analyticAt
    have he : (fun u : ℂ => parameterJet n f (u, p.2)) =ᶠ[𝓝 p.1]
        fun u => iteratedDeriv n (fun v : ℂ => f (v, p.2)) u :=
      hnear.mono fun u hu => ih hu
    change fderiv ℂ (parameterJet n f) p ((1 : ℂ), (0 : E)) = _
    rw [parameter_first_deriv_eq (parameterJet_analyticAt hf n), iteratedDeriv_succ]
    exact he.deriv_eq

/-- All fixed parameter derivatives remain jointly analytic in the full
complex parameter and auxiliary variables on the same local domain. -/
theorem parameterIteratedDeriv_analyticAt {f : ℂ × E → ℂ} {p : ℂ × E}
    (hf : AnalyticAt ℂ f p) (n : ℕ) :
    AnalyticAt ℂ (fun q : ℂ × E => iteratedDeriv n (fun u : ℂ => f (u, q.2)) q.1) p :=
  (parameterJet_analyticAt hf n).congr
    (hf.eventually_analyticAt.mono fun _ hq => parameterJet_eq_iteratedDeriv hq n)

end
end IsingBulk.AnisoF002.RegularTail.C03


namespace IsingBulk.AnisoF002.RegularTail.C03
noncomputable section
open Set Filter MeasureTheory
open scoped Topology

variable {X E : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [NormedAddCommGroup E] [NormedSpace ℂ E]

omit [MeasurableSpace X] [BorelSpace X] in
theorem joint_analytic_compact_parameter_disk {f : ℂ × E → ℂ} {g : X → E}
    {K : Set X} {t : ℂ} (hK : IsCompact K) (hg : Continuous g)
    (hf : ∀ x ∈ K, AnalyticAt ℂ f (t, g x)) :
    ∃ r : ℝ, 0 < r ∧ ∀ u ∈ Metric.closedBall t r, ∀ x ∈ K,
      AnalyticAt ℂ f (u, g x) := by
  have hm : Continuous (fun p : ℂ × X => (p.1, g p.2)) :=
    continuous_fst.prodMk (hg.comp continuous_snd)
  have ho : IsOpen {p : ℂ × X | AnalyticAt ℂ f (p.1, g p.2)} :=
    (isOpen_analyticAt ℂ f).preimage hm
  have hs : ({t} : Set ℂ) ×ˢ K ⊆ {p : ℂ × X | AnalyticAt ℂ f (p.1, g p.2)} := by
    rintro p ⟨hp, hx⟩
    change AnalyticAt ℂ f (p.1, g p.2)
    rw [Set.mem_singleton_iff.mp hp]
    exact hf p.2 hx
  obtain ⟨r, hr, hsub⟩ := (isCompact_singleton.prod hK).exists_cthickening_subset_open ho hs
  refine ⟨r, hr, ?_⟩
  intro u hu x hx
  apply hsub (a := (u, x))
  apply Metric.mem_cthickening_of_dist_le (u, x) (t, x) r (({t} : Set ℂ) ×ˢ K)
    ⟨by simp, hx⟩
  simpa only [Prod.dist_eq, dist_self, max_eq_left (dist_nonneg : 0 ≤ dist u t)] using
    Metric.mem_closedBall.mp hu

theorem integrable_of_carried_compact {μ : Measure X} [IsFiniteMeasure μ]
    {K : Set X} {F : X → ℂ} (hK : IsCompact K) (hμ : ∀ᵐ x ∂μ, x ∈ K)
    (hF : ContinuousOn F K) : Integrable F μ := by
  have h := hF.integrableOn_compact (μ := μ) hK
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hμ] at h

theorem integral_hasDerivAt_of_joint_analytic {μ : Measure X} [IsFiniteMeasure μ]
    {f : ℂ × E → ℂ} {g : X → E} {K : Set X} {t : ℂ}
    (hK : IsCompact K) (hμ : ∀ᵐ x ∂μ, x ∈ K) (hg : Continuous g)
    (hf : ∀ x ∈ K, AnalyticAt ℂ f (t, g x)) :
    Integrable (fun x => deriv (fun u : ℂ => f (u, g x)) t) μ ∧
      HasDerivAt (fun u : ℂ => ∫ x, f (u, g x) ∂μ)
        (∫ x, deriv (fun u : ℂ => f (u, g x)) t ∂μ) t := by
  obtain ⟨r, hr, hnear⟩ := joint_analytic_compact_parameter_disk hK hg hf
  let F : ℂ → X → ℂ := fun u x => f (u, g x)
  let F' : ℂ → X → ℂ := fun u x => deriv (fun v : ℂ => f (v, g x)) u
  have hm : Continuous (fun p : ℂ × X => (p.1, g p.2)) :=
    continuous_fst.prodMk (hg.comp continuous_snd)
  have h0 (u : ℂ) (hu : u ∈ Metric.closedBall t r) : ContinuousOn (F u) K := by
    intro x hx
    exact ((hnear u hu x hx).continuousAt.comp
      (f := fun y : X => (u, g y)) (continuousAt_const.prodMk hg.continuousAt)).continuousWithinAt
  have h1 : ContinuousOn (fun p : ℂ × X => F' p.1 p.2) (Metric.closedBall t r ×ˢ K) := by
    intro p hp
    have ha := parameterIteratedDeriv_analyticAt (hnear p.1 hp.1 p.2 hp.2) 1
    have hc := ha.continuousAt.comp (f := fun q : ℂ × X => (q.1, g q.2)) hm.continuousAt
    simpa only [iteratedDeriv_one, Function.comp_def] using hc.continuousWithinAt
  have ht : t ∈ Metric.closedBall t r := Metric.mem_closedBall_self hr.le
  have h1t : ContinuousOn (F' t) K := by
    intro x hx
    have ha := parameterIteratedDeriv_analyticAt (hf x hx) 1
    have hc := ha.continuousAt.comp
      (f := fun y : X => (t, g y)) (continuousAt_const.prodMk hg.continuousAt)
    simpa only [iteratedDeriv_one, Function.comp_def] using hc.continuousWithinAt
  obtain ⟨M, hM⟩ := ((isCompact_closedBall t r).prod hK).exists_bound_of_continuousOn h1
  apply hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := F') (s := Metric.closedBall t r) (bound := fun _ => M)
    (Metric.closedBall_mem_nhds t hr)
  · filter_upwards [Metric.closedBall_mem_nhds t hr] with u hu
    exact (integrable_of_carried_compact hK hμ (h0 u hu)).aestronglyMeasurable
  · exact integrable_of_carried_compact hK hμ (h0 t ht)
  · exact (integrable_of_carried_compact hK hμ h1t).aestronglyMeasurable
  · exact hμ.mono fun x hx u hu => hM (u, x) ⟨hu, hx⟩
  · exact integrable_const M
  · exact hμ.mono fun x hx u hu =>
      ((hnear u hu x hx).comp (f := fun v : ℂ => (v, g x))
        (analyticAt_id.prod analyticAt_const)).differentiableAt.hasDerivAt

end
end IsingBulk.AnisoF002.RegularTail.C03


namespace IsingBulk.AnisoF002.RegularTail.C03
noncomputable section
open Set Filter MeasureTheory
open scoped Topology

theorem analyticAt_integral_of_joint_analytic
    {X E : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    {μ : Measure X} [IsFiniteMeasure μ]
    {f : ℂ × E → ℂ} {g : X → E} {K : Set X} {t : ℂ}
    (hK : IsCompact K) (hμ : ∀ᵐ x ∂μ, x ∈ K) (hg : Continuous g)
    (hf : ∀ x ∈ K, AnalyticAt ℂ f (t, g x)) :
    AnalyticAt ℂ (fun u : ℂ => ∫ x, f (u, g x) ∂μ) t := by
  obtain ⟨r, hr, hnear⟩ := joint_analytic_compact_parameter_disk hK hg hf
  apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
  filter_upwards [Metric.closedBall_mem_nhds t hr] with u hu
  exact (integral_hasDerivAt_of_joint_analytic hK hμ hg (hnear u hu)).2.differentiableAt

end
end IsingBulk.AnisoF002.RegularTail.C03


namespace BoundaryJets.Appendix
noncomputable section
open Complex Filter Set Metric MeasureTheory
open IsingBulk.AnisoF002.NegativeHT.Angular
open scoped Topology
set_option backward.isDefEq.respectTransparency false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem complexPlaneEmbedding_antipode {d : ℕ} (theta : AngularSphere d) :
    complexPlaneEmbedding (angularAntipode d theta).val=-complexPlaneEmbedding theta.val := by
  apply Subtype.ext
  funext i
  change ((-(theta.val : Ambient d) i : ℝ) : ℂ)=-((theta.val : Ambient d) i : ℂ)
  exact Complex.ofReal_neg _

end
end BoundaryJets.Appendix


namespace BoundaryJets.Differential
noncomputable section
open Filter Set
open scoped Topology ContDiff
set_option maxHeartbeats 1000000

/-- The local branch and its uniqueness, for an arbitrary Banach parameter
space and a scalar holomorphic equation. -/
theorem exists_analytic_implicit_branch
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {F : E × ℂ → ℂ} {v : E} {b : ℂ}
    (hF : AnalyticAt ℂ F (v,b)) (hz : F (v,b)=0)
    (hd : deriv (fun y => F (v,y)) b ≠ 0) :
    ∃ g : E → ℂ, AnalyticAt ℂ g v ∧ g v=b ∧
      ∀ᶠ w in 𝓝 (v,b), (F w=0 ↔ g w.1=w.2) := by
  have hc : ContDiffAt ℂ ω F (v,b) := hF.contDiffAt
  have hin : HasFDerivAt (fun y : ℂ => (v,y)) (ContinuousLinearMap.inr ℂ E ℂ) b := by
    simpa using ((ContinuousLinearMap.inr ℂ E ℂ).hasFDerivAt (x := b)).const_add (v,0)
  have hcomp := hF.differentiableAt.hasFDerivAt.comp b hin
  have hpart := (hF.fun_comp_of_eq (f := fun y : ℂ => (v,y))
    (analyticAt_const.prod analyticAt_id) rfl).differentiableAt.hasDerivAt
  let c := deriv (fun y => F (v,y)) b
  have he : fderiv ℂ F (v,b) ∘L ContinuousLinearMap.inr ℂ E ℂ =
      (ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 c hd)).toContinuousLinearMap :=
    hcomp.unique (hpart.hasFDerivAt_equiv hd)
  have hi : (fderiv ℂ F (v,b) ∘L ContinuousLinearMap.inr ℂ E ℂ).IsInvertible :=
    ⟨ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 c hd), he.symm⟩
  refine ⟨hc.implicitFunction (by simp) hi,
    (hc.contDiffAt_implicitFunction (by simp) hi).analyticAt,
    hc.implicitFunction_apply_self (by simp) hi, ?_⟩
  simpa only [hz] using hc.eventually_apply_eq_iff_implicitFunction (by simp) hi

end
end BoundaryJets.Differential


namespace BoundaryJets.Appendix
noncomputable section
open Complex Filter Set Metric Asymptotics
open scoped Topology
set_option backward.isDefEq.respectTransparency false

variable {E : Type*} [NormedAddCommGroup E]

def collisionRemainderWeight (p : ℂ × E) : ℝ :=
  ‖p.1‖^2+‖p.1‖*‖p.2‖+‖p.2‖^3

theorem collisionRemainderWeight_isBigO :
    (collisionRemainderWeight (E := E)) =O[𝓝 0] (fun p : ℂ × E => ‖p‖^2) := by
  apply IsBigO.of_bound 3
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ × E) zero_lt_one] with p hp
  have hp1 : ‖p‖ < 1 := by simpa only [Metric.mem_ball,dist_zero_right] using hp
  have hfst := norm_fst_le p
  have hsnd := norm_snd_le p
  have h1 : ‖p.1‖^2 ≤ ‖p‖^2 := pow_le_pow_left₀ (norm_nonneg _) hfst 2
  have h2 : ‖p.1‖*‖p.2‖ ≤ ‖p‖^2 := by
    simpa only [pow_two] using mul_le_mul hfst hsnd (norm_nonneg _) (norm_nonneg _)
  have h3 : ‖p.2‖^3 ≤ ‖p‖^2 := by
    calc
      _ = ‖p.2‖^2*‖p.2‖ := by ring
      _ ≤ ‖p.2‖^2*1 := mul_le_mul_of_nonneg_left (hsnd.trans hp1.le) (sq_nonneg _)
      _ = ‖p.2‖^2 := mul_one _
      _ ≤ ‖p‖^2 := pow_le_pow_left₀ (norm_nonneg _) hsnd 2
  simp only [collisionRemainderWeight,Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ ‖p.1‖^2+‖p.1‖*‖p.2‖+‖p.2‖^3),
    abs_of_nonneg (sq_nonneg ‖p‖)]
  linarith

theorem collision_linear_remainder {D : ℂ × E → ℂ} {Q : E → ℂ} {d h : ℂ}
    (hQ : Q =O[𝓝 0] (fun v : E => ‖v‖^2))
    (hR : (fun p : ℂ × E => D p-d*p.1-h*Q p.2) =O[𝓝 0] collisionRemainderWeight) :
    (fun p : ℂ × E => D p-d*p.1) =O[𝓝 0] (fun p : ℂ × E => ‖p‖^2) := by
  have hproj : (fun p : ℂ × E => ‖p.2‖^2) =O[𝓝 0] (fun p : ℂ × E => ‖p‖^2) := by
    apply IsBigO.of_bound 1
    filter_upwards [] with p
    simpa only [Real.norm_eq_abs,abs_pow,abs_norm,one_mul] using
      pow_le_pow_left₀ (norm_nonneg _) (norm_snd_le p) 2
  have hQ' := (hQ.comp_tendsto (continuous_snd.tendsto (0 : ℂ × E))).trans hproj
  have hh := (hR.trans collisionRemainderWeight_isBigO).add (hQ'.const_mul_left h)
  convert hh using 1
  funext p
  dsimp only [Function.comp_def]
  ring

theorem collision_first_differential [NormedSpace ℂ E] {D : ℂ × E → ℂ} {Q : E → ℂ} {d h : ℂ}
    (hQ : Q =O[𝓝 0] (fun v : E => ‖v‖^2))
    (hR : (fun p : ℂ × E => D p-d*p.1-h*Q p.2) =O[𝓝 0] collisionRemainderWeight) :
    D (0,0)=0 ∧ HasFDerivAt D (d • ContinuousLinearMap.fst ℂ ℂ E) (0,0) := by
  have hlin := collision_linear_remainder hQ hR
  have hlin' : (fun p : ℂ × E => D p-d*p.1) =O[𝓝 0]
      (fun p : ℂ × E => ‖p-0‖^2) := by simpa only [sub_zero] using hlin
  have hzero : D (0,0)=0 := by
    change D (0 : ℂ × E)=0
    simpa only [Prod.fst_zero,mul_zero,sub_zero] using hlin'.eq_zero_of_norm_pow (by decide)
  refine ⟨hzero,?_⟩
  change HasFDerivAt D (d • ContinuousLinearMap.fst ℂ ℂ E) (0 : ℂ × E)
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have hs := hlin.trans_isLittleO (isLittleO_norm_pow_id (E' := ℂ × E) (by norm_num : 1<2))
  have hz : D (0 : ℂ × E)=0 := by simpa only [Prod.zero_eq_mk] using hzero
  simpa [hz] using hs

theorem collision_zero_graph [NormedSpace ℂ E] [CompleteSpace E] {D : ℂ × E → ℂ} {Q : E → ℂ} {d h : ℂ}
    (hD : AnalyticAt ℂ D (0,0)) (hd : d≠0)
    (hQ : Q =O[𝓝 0] (fun v : E => ‖v‖^2))
    (hR : (fun p : ℂ × E => D p-d*p.1-h*Q p.2) =O[𝓝 0] collisionRemainderWeight) :
    ∃ omega : E → ℂ, AnalyticAt ℂ omega 0 ∧ omega 0=0 ∧
      fderiv ℂ omega 0=0 ∧
      (∀ᶠ v in 𝓝 (0 : E), D (omega v,v)=0) ∧
      (∀ᶠ p in 𝓝 ((0 : ℂ),(0 : E)), D p=0 ↔ p.1=omega p.2) := by
  obtain ⟨hzero,hlin⟩ := collision_first_differential hQ hR
  have hdz : HasDerivAt (fun z : ℂ => D (z,(0 : E))) d 0 := by
    have hline : HasDerivAt (fun z : ℂ => (z,(0 : E))) (1,0) 0 :=
      (hasDerivAt_id (0 : ℂ)).prodMk (hasDerivAt_const (0 : ℂ) (0 : E))
    have hh := hlin.comp_hasDerivAt (f := fun z : ℂ => (z,(0 : E))) (0 : ℂ) hline
    change HasDerivAt (fun z : ℂ => D (z,(0 : E))) (d*1) 0 at hh
    simpa only [mul_one] using hh
  have hswap : AnalyticAt ℂ (fun p : E × ℂ => D (p.2,p.1)) (0,0) :=
    hD.comp (f := fun p : E × ℂ => (p.2,p.1)) (analyticAt_snd.prod analyticAt_fst)
  obtain ⟨omega,homega,homega0,hgraph⟩ :=
    BoundaryJets.Differential.exists_analytic_implicit_branch hswap hzero (by rwa [hdz.deriv])
  have hcurve : Tendsto (fun v : E => (v,omega v)) (𝓝 0) (𝓝 (0,0)) := by
    simpa only [id_eq,homega0] using tendsto_id.prodMk_nhds homega.continuousAt.tendsto
  have hroot : ∀ᶠ v in 𝓝 (0 : E), D (omega v,v)=0 := by
    filter_upwards [hcurve.eventually hgraph] with v hv
    exact hv.mpr rfl
  have hflat : fderiv ℂ omega 0=0 := by
    have hline : HasFDerivAt (fun v : E => (omega v,v))
        ((fderiv ℂ omega 0).prod (ContinuousLinearMap.id ℂ E)) 0 := by
      simpa only [id_eq] using homega.differentiableAt.hasFDerivAt.prodMk (hasFDerivAt_id (0 : E))
    have hlin' : HasFDerivAt D (d • ContinuousLinearMap.fst ℂ ℂ E) (omega 0,0) := by
      simpa only [homega0] using hlin
    have hh := hlin'.comp (f := fun v : E => (omega v,v)) (0 : E) hline
    have hz : HasFDerivAt (fun v : E => D (omega v,v)) (0 : E →L[ℂ] ℂ) 0 := by
      apply (hasFDerivAt_const (𝕜 := ℂ) (0 : ℂ) (0 : E)).congr_of_eventuallyEq
      exact hroot
    have he := hh.unique hz
    ext v
    have hv := congrArg (fun L : E →L[ℂ] ℂ => L v) he
    change d * (fderiv ℂ omega 0) v=0 at hv
    change (fderiv ℂ omega 0) v=0
    exact (mul_eq_zero.mp hv).resolve_left hd
  refine ⟨omega,homega,homega0,hflat,hroot,?_⟩
  have ht : Tendsto (fun p : ℂ × E => (p.2,p.1)) (𝓝 (0,0)) (𝓝 (0,0)) :=
    continuous_snd.continuousAt.tendsto.prodMk_nhds continuous_fst.continuousAt.tendsto
  filter_upwards [ht.eventually hgraph] with p hp
  exact hp.trans eq_comm

end
end BoundaryJets.Appendix


namespace IsingBulk.Anisotropic.NegativeNormalForm
noncomputable section
open scoped Topology BigOperators
open Set MeasureTheory

private theorem norm_integral_unit_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : ℝ → F) (C : ℝ) (h : ∀ s ∈ Icc (0:ℝ) 1, ‖f s‖ ≤ C) :
    ‖∫ s in Icc (0:ℝ) 1, f s‖ ≤ C := by
  simpa only [Real.volume_real_Icc_of_le zero_le_one,sub_zero,mul_one] using
    norm_setIntegral_le_of_norm_le_const (μ := (volume : Measure ℝ)) (isCompact_Icc.measure_lt_top) h

theorem analyticAt_integral_linear_contractions
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (f : E → F) (hf : AnalyticAt ℂ f 0) (A : ℝ → E →L[ℂ] E)
    (hA : Continuous A) (hbound : ∀ s ∈ Icc (0:ℝ) 1, ‖A s‖ ≤ 1) :
    AnalyticAt ℂ (fun x => ∫ s in Icc (0:ℝ) 1, f (A s x)) 0 := by
  obtain ⟨p,R,hp⟩ := hf
  obtain ⟨r,hr0,hrR⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hp.r_pos
  let b (n : ℕ) (s : ℝ) := p.compContinuousLinearMap (A s) n
  let q : FormalMultilinearSeries ℂ E F := fun n => ∫ s in Icc (0:ℝ) 1, b n s
  have hbcont (n : ℕ) : Continuous (b n) := by
    exact (ContinuousMultilinearMap.compContinuousLinearMapLRight (E := fun _ : Fin n => E) (p n)).cont.comp
      (continuous_pi (fun _ => hA))
  have hbint (n : ℕ) : IntegrableOn (b n) (Icc (0:ℝ) 1) :=
    (hbcont n).continuousOn.integrableOn_compact isCompact_Icc
  have hbnorm (n : ℕ) (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : ‖b n s‖ ≤ ‖p n‖ := by
    calc
      _ ≤ ‖p n‖*‖A s‖^n := p.norm_compContinuousLinearMap_le (A s) n
      _ ≤ ‖p n‖*1^n := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hbound s hs) n) (norm_nonneg _)
      _ = _ := by simp
  have hqnorm (n : ℕ) : ‖q n‖ ≤ ‖p n‖ := norm_integral_unit_le (b n) _ (hbnorm n)
  have hpr : (r:ENNReal)<p.radius := hrR.trans_le hp.r_le
  have hqr : (r:ENNReal) ≤ q.radius := q.le_radius_of_summable
    (Summable.of_nonneg_of_le (fun n => by positivity)
      (fun n => mul_le_mul_of_nonneg_right (hqnorm n) (by positivity)) (p.summable_norm_mul_pow hpr))
  refine ⟨q,r,hqr,hr0,?_⟩
  intro y hy
  have hy' : (‖y‖₊:ENNReal)<r := mem_eball_zero_iff.mp hy
  have hseries := p.summable_norm_mul_pow (hy'.trans hpr)
  let G (n : ℕ) (s : ℝ) := b n s (fun _ => y)
  have hGint (n : ℕ) : IntegrableOn (G n) (Icc (0:ℝ) 1) :=
    ((ContinuousMultilinearMap.apply ℂ (fun _ : Fin n => E) F (fun _ => y)).integrable_comp (hbint n))
  have hGnorm (n : ℕ) (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : ‖G n s‖ ≤ ‖p n‖*‖y‖^n := by
    calc
      _ ≤ ‖b n s‖*∏ _i : Fin n, ‖y‖ := (b n s).le_opNorm _
      _ = ‖b n s‖*‖y‖^n := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (hbnorm n s hs) (by positivity)
  have hsumInt : Summable (fun n => ∫ s in Icc (0:ℝ) 1, ‖G n s‖) := by
    apply Summable.of_nonneg_of_le (fun _ => integral_nonneg (fun _ => norm_nonneg _)) _ hseries
    intro n
    rw [← Real.norm_of_nonneg (integral_nonneg (fun s => norm_nonneg (G n s)))]
    exact norm_integral_unit_le (fun s => ‖G n s‖) _ (fun s hs => by simpa only [norm_norm,coe_nnnorm] using hGnorm n s hs)
  have hsum := hasSum_integral_of_summable_integral_norm hGint hsumInt
  have heq (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : (∑' n, G n s)=f (A s y) := by
    have hay : ‖A s y‖ ≤ ‖y‖ := (A s).le_opNorm y |>.trans (by
      simpa using mul_le_mul_of_nonneg_right (hbound s hs) (norm_nonneg y))
    have hay' : (‖A s y‖₊:ENNReal) ≤ ‖y‖₊ := by exact_mod_cast hay
    have hball : A s y ∈ Metric.eball (0:E) R := mem_eball_zero_iff.mpr (hay'.trans_lt (hy'.trans hrR))
    simpa only [G,b,FormalMultilinearSeries.compContinuousLinearMap,
      ContinuousMultilinearMap.compContinuousLinearMap_apply,zero_add] using (hp.hasSum hball).tsum_eq
  have hcoeff (n : ℕ) : q n (fun _ => y)=∫ s in Icc (0:ℝ) 1, G n s :=
    ContinuousMultilinearMap.integral_apply (hbint n) (fun _ => y)
  simp only [zero_add]
  rw [show (fun n => q n (fun _ => y))=(fun n => ∫ s in Icc (0:ℝ) 1, G n s) from funext hcoeff]
  convert hsum using 1
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  exact (heq s hs).symm

end
end IsingBulk.Anisotropic.NegativeNormalForm


noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace IsingBulk.Anisotropic.NegativeNormalForm
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

def coordinateContraction (s : ℝ) : (E × ℂ) →L[ℂ] (E × ℂ) :=
  (ContinuousLinearMap.inl ℂ E ℂ).comp (ContinuousLinearMap.fst ℂ E ℂ) +
    (s : ℂ) • (ContinuousLinearMap.inr ℂ E ℂ).comp (ContinuousLinearMap.snd ℂ E ℂ)

@[simp] theorem coordinateContraction_apply (s : ℝ) (z : E × ℂ) :
    coordinateContraction s z = (z.1,(s : ℂ)*z.2) := by
  simp [coordinateContraction]

theorem coordinateContraction_continuous :
    Continuous (coordinateContraction : ℝ → (E × ℂ) →L[ℂ] (E × ℂ)) :=
  continuous_const.add (Complex.continuous_ofReal.smul continuous_const)

theorem coordinateContraction_norm (s : ℝ) (hs : s ∈ Icc 0 1) :
    ‖coordinateContraction (E := E) s‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro z
  simp only [coordinateContraction_apply,Prod.norm_def,norm_mul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg hs.1,one_mul]
  exact max_le_max le_rfl (mul_le_of_le_one_left (norm_nonneg _) hs.2)

def coordinateHadamard (f : E × ℂ → ℂ) (z : E × ℂ) : ℂ :=
  ∫ s : ℝ in Icc 0 1, fderiv ℂ f (coordinateContraction s z) (0,1)

theorem coordinateHadamard_analyticAt {f : E × ℂ → ℂ} (hf : AnalyticAt ℂ f 0) :
    AnalyticAt ℂ (coordinateHadamard f) 0 := by
  let L : ((E × ℂ) →L[ℂ] ℂ) →L[ℂ] ℂ := ContinuousLinearMap.apply ℂ ℂ (0,1)
  exact analyticAt_integral_linear_contractions _ ((L.analyticAt _).comp hf.fderiv)
    coordinateContraction coordinateContraction_continuous coordinateContraction_norm

@[simp] theorem coordinateHadamard_zero (f : E × ℂ → ℂ) :
    coordinateHadamard f 0 = fderiv ℂ f 0 (0,1) := by
  simp [coordinateHadamard]
  rfl

/-- The quotient is analytic on the whole neighborhood, including the divisor itself. -/
theorem coordinateHadamard_identity {f : E × ℂ → ℂ} (hf : AnalyticAt ℂ f 0) :
    ∀ᶠ z : E × ℂ in 𝓝 0, f z - f (z.1,0) = z.2 * coordinateHadamard f z := by
  let g : E × ℂ → ℂ := fun z => fderiv ℂ f z (0,1)
  let L : ((E × ℂ) →L[ℂ] ℂ) →L[ℂ] ℂ := ContinuousLinearMap.apply ℂ ℂ (0,1)
  have hg : AnalyticAt ℂ g 0 := by
    convert! ((L.analyticAt _).comp hf.fderiv) using 1
  obtain ⟨r,hr,hrf⟩ := Metric.eventually_nhds_iff.mp
    (hf.eventually_analyticAt.and hg.eventually_analyticAt)
  filter_upwards [Metric.ball_mem_nhds (0 : E × ℂ) hr] with z hz
  have hz' : ‖z‖ < r := by simpa using hz
  have hlocal (s : ℝ) (hs : s ∈ Icc 0 1) :
      AnalyticAt ℂ f (coordinateContraction s z) ∧
      AnalyticAt ℂ g (coordinateContraction s z) := by
    apply hrf
    simp only [dist_zero_right]
    calc
      ‖coordinateContraction s z‖ ≤ ‖coordinateContraction (E := E) s‖ * ‖z‖ :=
        (coordinateContraction s).le_opNorm z
      _ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right (coordinateContraction_norm s hs) (norm_nonneg z)
      _ < r := by simpa using hz'
  have hcurve : Continuous (fun s : ℝ => coordinateContraction s z) := by
    simp only [coordinateContraction_apply]
    fun_prop
  have hc : ContinuousOn (fun s : ℝ => g (coordinateContraction s z)) (Icc 0 1) := by
    intro s hs
    exact ((hlocal s hs).2.continuousAt.comp (f := fun u : ℝ => coordinateContraction u z)
      hcurve.continuousAt).continuousWithinAt
  have hint : IntervalIntegrable (fun s : ℝ => z.2 * g (coordinateContraction s z))
      volume 0 1 := (hc.const_mul z.2).intervalIntegrable_of_Icc (by norm_num)
  have hd (s : ℝ) (hs : s ∈ uIcc 0 1) :
      HasDerivAt (fun u : ℝ => f (z.1,(u : ℂ)*z.2))
        (z.2 * g (coordinateContraction s z)) s := by
    have hs' : s ∈ Icc 0 1 := by simpa using hs
    have hfa : DifferentiableAt ℂ f (z.1,(s : ℂ)*z.2) := by
      simpa using (hlocal s hs').1.differentiableAt
    have hline : HasDerivAt (fun u : ℂ => (z.1,u*z.2)) (0,z.2) (s : ℂ) := by
      simpa using (hasDerivAt_const (s : ℂ) z.1).prodMk ((hasDerivAt_id (s : ℂ)).mul_const z.2)
    have h := (hfa.hasFDerivAt.comp_hasDerivAt (f := fun u : ℂ => (z.1,u*z.2)) (s : ℂ) hline).comp_ofReal
    have heval : fderiv ℂ f (z.1,(s : ℂ)*z.2) ((0 : E),z.2) =
        z.2 * g (coordinateContraction s z) := by
      rw [show ((0 : E),z.2) = z.2 • ((0 : E),(1 : ℂ)) by simp]
      rw [map_smul]
      simp only [g,coordinateContraction_apply,smul_eq_mul]
    rw [heval] at h
    convert! h using 1
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1),
    ← integral_Icc_eq_integral_Ioc] at h
  simpa [coordinateHadamard,g] using h.symm

end IsingBulk.Anisotropic.NegativeNormalForm


namespace IsingBulk.Anisotropic.NegativeNormalForm
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

 theorem coordinateHadamard_axis_translate (f : E × ℂ → ℂ) (a : E) (z : E × ℂ) :
    coordinateHadamard (fun w => f ((a,0)+w)) z=coordinateHadamard f ((a,0)+z) := by
  unfold coordinateHadamard
  congr 1
  funext s
  rw [fderiv_comp_add_left]
  congr 1
  simp only [coordinateContraction_apply,Prod.fst_add,Prod.snd_add,zero_add]
  simp only [Prod.mk_add_mk,zero_add]

 theorem coordinateHadamard_analyticAt_axis {f : E × ℂ → ℂ} (a : E)
    (hf : AnalyticAt ℂ f (a,0)) : AnalyticAt ℂ (coordinateHadamard f) (a,0) := by
  have ht : AnalyticAt ℂ (fun w => f ((a,0)+w)) 0 :=
    hf.comp_of_eq (analyticAt_const.add analyticAt_id) (by simp)
  have hq := coordinateHadamard_analyticAt ht
  have hinner : AnalyticAt ℂ (fun w : E × ℂ => w-(a,0)) (a,0) := analyticAt_id.sub analyticAt_const
  have hh := hq.comp_of_eq hinner (sub_self (a,0))
  convert hh using 1
  funext w
  simp only [Function.comp_apply]
  rw [coordinateHadamard_axis_translate]
  congr 1
  abel

/-- Fundamental theorem of calculus on the actual whole coordinate segment. -/
theorem coordinateHadamard_identity_on_segment {f : E × ℂ → ℂ} (z : E × ℂ)
    (hf : ∀ s : ℝ, s∈Icc 0 1 → AnalyticAt ℂ f (coordinateContraction s z)) :
    f z-f (z.1,0)=z.2*coordinateHadamard f z := by
  let g : E × ℂ → ℂ := fun z => fderiv ℂ f z (0,1)
  let L : ((E × ℂ) →L[ℂ] ℂ) →L[ℂ] ℂ := ContinuousLinearMap.apply ℂ ℂ (0,1)
  have hg (s : ℝ) (hs : s∈Icc 0 1) : AnalyticAt ℂ g (coordinateContraction s z) := by
    convert! ((L.analyticAt _).comp (hf s hs).fderiv) using 1
  have hcurve : Continuous (fun s : ℝ => coordinateContraction s z) := by
    simp only [coordinateContraction_apply]
    fun_prop
  have hc : ContinuousOn (fun s : ℝ => g (coordinateContraction s z)) (Icc 0 1) := by
    intro s hs
    exact ((hg s hs).continuousAt.comp (f := fun u : ℝ => coordinateContraction u z)
      hcurve.continuousAt).continuousWithinAt
  have hint : IntervalIntegrable (fun s : ℝ => z.2*g (coordinateContraction s z)) volume 0 1 :=
    (hc.const_mul z.2).intervalIntegrable_of_Icc (by norm_num)
  have hd (s : ℝ) (hs : s∈uIcc 0 1) :
      HasDerivAt (fun u : ℝ => f (z.1,(u:ℂ)*z.2)) (z.2*g (coordinateContraction s z)) s := by
    have hs' : s∈Icc 0 1 := by simpa using hs
    have hfa : DifferentiableAt ℂ f (z.1,(s:ℂ)*z.2) := by simpa using (hf s hs').differentiableAt
    have hline : HasDerivAt (fun u : ℂ => (z.1,u*z.2)) (0,z.2) (s:ℂ) := by
      simpa using (hasDerivAt_const (s:ℂ) z.1).prodMk ((hasDerivAt_id (s:ℂ)).mul_const z.2)
    have h := (hfa.hasFDerivAt.comp_hasDerivAt (f := fun u : ℂ => (z.1,u*z.2)) (s:ℂ) hline).comp_ofReal
    have heval : fderiv ℂ f (z.1,(s:ℂ)*z.2) ((0:E),z.2)=z.2*g (coordinateContraction s z) := by
      rw [show ((0:E),z.2)=z.2 • ((0:E),(1:ℂ)) by simp,map_smul]
      simp only [g,coordinateContraction_apply,smul_eq_mul]
    rw [heval] at h
    convert! h using 1
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1),
    ← integral_Icc_eq_integral_Ioc] at h
  simpa [coordinateHadamard,g] using h.symm

end
end IsingBulk.Anisotropic.NegativeNormalForm

