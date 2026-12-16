import IsingCommon.UISDCLocalA4AngularPreparation

/-! Original-route support for the local collision period. The declaration-level source ranges and roles are recorded in a4-reuse-declarations.tsv. -/

namespace BoundaryJets.Appendix
noncomputable section
open Filter
open scoped Topology
open IsingBulk.Anisotropic.NegativeNormalForm
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

def graphCenteredFunction (F : E × ℂ → ℂ) (g : E → ℂ) (a : E)
    (w : E × ℂ) : ℂ := F (a+w.1,w.2+g (a+w.1))

def movingGraphQuotient (F : E × ℂ → ℂ) (g : E → ℂ) (a : E)
    (w : E × ℂ) : ℂ :=
  coordinateHadamard (graphCenteredFunction F g a) (w.1-a,w.2-g w.1)

theorem graphCenteredFunction_analyticAt {F : E × ℂ → ℂ} {g : E → ℂ} {a : E}
    (hf : AnalyticAt ℂ F (a,g a)) (hg : AnalyticAt ℂ g a) :
    AnalyticAt ℂ (graphCenteredFunction F g a) 0 := by
  have hp : AnalyticAt ℂ (fun w : E × ℂ => a+w.1) 0 :=
    analyticAt_const.add analyticAt_fst
  have hgp : AnalyticAt ℂ (fun w : E × ℂ => g (a+w.1)) 0 :=
    hg.comp_of_eq hp (by simp)
  exact hf.comp_of_eq (hp.prod (analyticAt_snd.add hgp)) (by simp)

theorem movingGraphQuotient_analyticAt {F : E × ℂ → ℂ} {g : E → ℂ} {a : E}
    (hf : AnalyticAt ℂ F (a,g a)) (hg : AnalyticAt ℂ g a) :
    AnalyticAt ℂ (movingGraphQuotient F g a) (a,g a) := by
  have hH := coordinateHadamard_analyticAt (graphCenteredFunction_analyticAt hf hg)
  have hin : AnalyticAt ℂ (fun w : E × ℂ => (w.1-a,w.2-g w.1)) (a,g a) :=
    (analyticAt_fst.sub analyticAt_const).prod
      (analyticAt_snd.sub (hg.comp analyticAt_fst))
  exact hH.comp_of_eq hin (by simp)

theorem movingGraphQuotient_identity {F : E × ℂ → ℂ} {g : E → ℂ} {a : E}
    (hf : AnalyticAt ℂ F (a,g a)) (hg : AnalyticAt ℂ g a) :
    ∀ᶠ w : E × ℂ in 𝓝 (a,g a),
      F w-F (w.1,g w.1)=(w.2-g w.1)*movingGraphQuotient F g a w := by
  have hH := coordinateHadamard_identity (graphCenteredFunction_analyticAt hf hg)
  have hin : ContinuousAt (fun w : E × ℂ => (w.1-a,w.2-g w.1)) (a,g a) :=
    (continuousAt_fst.sub continuousAt_const).prodMk
      (continuousAt_snd.sub (hg.continuousAt.comp continuousAt_fst))
  have ht : Tendsto (fun w : E × ℂ => (w.1-a,w.2-g w.1)) (𝓝 (a,g a)) (𝓝 0) := by
    simpa only [sub_self,Prod.zero_eq_mk] using! hin.tendsto
  filter_upwards [ht.eventually hH] with w hw
  have he : a+(w.1-a)=w.1 := by abel
  simpa only [graphCenteredFunction,Prod.fst,Prod.snd,he,
    sub_add_cancel,zero_add,movingGraphQuotient,Prod.mk.eta] using hw

theorem movingGraphQuotient_center {F : E × ℂ → ℂ} {g : E → ℂ} {a : E}
    (hf : AnalyticAt ℂ F (a,g a)) (hg : AnalyticAt ℂ g a) :
    movingGraphQuotient F g a (a,g a)=deriv (fun z => F (a,z)) (g a) := by
  have hH := graphCenteredFunction_analyticAt hf hg
  have hline : HasDerivAt (fun z : ℂ => ((0 : E),z)) (0,1) 0 :=
    (hasDerivAt_const 0 (0 : E)).prodMk (hasDerivAt_id 0)
  have h1 := hH.differentiableAt.hasFDerivAt.comp_hasDerivAt 0 hline
  have h2 := hf.curry_right.differentiableAt.hasDerivAt.comp_of_eq 0
    ((hasDerivAt_id (0 : ℂ)).add_const (g a)) (by simp)
  have he : fderiv ℂ (graphCenteredFunction F g a) 0 (0,1)=
      deriv (fun z => F (a,z)) (g a) := by
    apply HasDerivAt.unique h1
    simpa only [graphCenteredFunction,Function.comp_def,Prod.fst,Prod.snd,
      add_zero,mul_one,id_eq] using! h2
  change coordinateHadamard (graphCenteredFunction F g a) (a-a,g a-g a)=_
  rw [sub_self,sub_self]
  exact (coordinateHadamard_zero _).trans he

/-- No nonvanishing derivative is assumed.  In the implicit-function
application, nonvanishing of this exact central derivative makes the quotient
a local analytic unit. -/
theorem exists_joint_moving_graph_division {F : E × ℂ → ℂ} {g : E → ℂ} {a : E}
    (hf : AnalyticAt ℂ F (a,g a)) (hg : AnalyticAt ℂ g a) :
    ∃ H : E × ℂ → ℂ, AnalyticAt ℂ H (a,g a) ∧
      H (a,g a)=deriv (fun z => F (a,z)) (g a) ∧
      ∀ᶠ w : E × ℂ in 𝓝 (a,g a),
        F w-F (w.1,g w.1)=(w.2-g w.1)*H w :=
  ⟨movingGraphQuotient F g a,movingGraphQuotient_analyticAt hf hg,
    movingGraphQuotient_center hf hg,movingGraphQuotient_identity hf hg⟩

end
end BoundaryJets.Appendix


namespace BoundaryJets.Appendix
noncomputable section
open Complex Filter Set Asymptotics
open scoped Topology
set_option backward.isDefEq.respectTransparency false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

theorem collision_analytic_factorization {D : ℂ × E → ℂ} {Q : E → ℂ} {d h : ℂ}
    (hD : AnalyticAt ℂ D (0,0)) (hd : d ≠ 0)
    (hQ : Q =O[𝓝 0] (fun v : E => ‖v‖^2))
    (hR : (fun p : ℂ × E => D p-d*p.1-h*Q p.2) =O[𝓝 0]
      collisionRemainderWeight) :
    ∃ (omega : E → ℂ) (U : ℂ × E → ℂ),
      AnalyticAt ℂ omega 0 ∧ omega 0 = 0 ∧ fderiv ℂ omega 0 = 0 ∧
      AnalyticAt ℂ U (0,0) ∧ U (0,0) = d ∧
      (∀ᶠ p in 𝓝 ((0 : ℂ),(0 : E)), U p ≠ 0) ∧
      (∀ᶠ p in 𝓝 ((0 : ℂ),(0 : E)), D p = (p.1-omega p.2)*U p) := by
  obtain ⟨omega,homega,homega0,hflat,hroot,-⟩ := collision_zero_graph hD hd hQ hR
  have hswap : AnalyticAt ℂ (fun w : E × ℂ => D (w.2,w.1)) (0,omega 0) := by
    simpa only [homega0,Function.comp_def] using
      hD.comp (f := fun w : E × ℂ => (w.2,w.1)) (analyticAt_snd.prod analyticAt_fst)
  obtain ⟨H,hH,hH0,hHid⟩ := exists_joint_moving_graph_division hswap homega
  let U : ℂ × E → ℂ := fun p => H (p.2,p.1)
  have hH' : AnalyticAt ℂ H ((0 : E),(0 : ℂ)) := by simpa only [homega0] using hH
  have hU : AnalyticAt ℂ U ((0 : ℂ),(0 : E)) :=
    hH'.comp (f := fun p : ℂ × E => (p.2,p.1)) (analyticAt_snd.prod analyticAt_fst)
  have hdz : deriv (fun z : ℂ => D (z,(0 : E))) 0 = d := by
    have hlin := (collision_first_differential hQ hR).2
    have hline : HasDerivAt (fun z : ℂ => (z,(0 : E))) (1,0) 0 :=
      (hasDerivAt_id (0 : ℂ)).prodMk (hasDerivAt_const (0 : ℂ) (0 : E))
    have hh := hlin.comp_hasDerivAt (f := fun z : ℂ => (z,(0 : E))) (0 : ℂ) hline
    change HasDerivAt (fun z : ℂ => D (z,(0 : E))) (d*1) 0 at hh
    simpa only [mul_one] using hh.deriv
  have hU0 : U (0,0) = d := by simpa only [U,homega0,hdz] using hH0
  have hUne : ∀ᶠ p in 𝓝 ((0 : ℂ),(0 : E)), U p ≠ 0 := by
    exact hU.continuousAt.eventually_ne (by rwa [hU0])
  refine ⟨omega,U,homega,homega0,hflat,hU,hU0,hUne,?_⟩
  have ht : Tendsto (fun p : ℂ × E => (p.2,p.1))
      (𝓝 ((0 : ℂ),(0 : E))) (𝓝 ((0 : E),omega 0)) := by
    simpa only [homega0] using
      (continuous_snd.continuousAt.tendsto.prodMk_nhds continuous_fst.continuousAt.tendsto :
        Tendsto (fun p : ℂ × E => (p.2,p.1)) (𝓝 (0,0)) (𝓝 (0,0)))
  have hs : Tendsto (fun p : ℂ × E => p.2) (𝓝 (0,0)) (𝓝 0) :=
    continuous_snd.continuousAt.tendsto
  filter_upwards [ht.eventually hHid,hs.eventually hroot] with p hp hr
  simpa only [U,hr,sub_zero,Prod.fst,Prod.snd,Prod.mk.eta] using hp

end
end BoundaryJets.Appendix


namespace BoundaryJets.Appendix
noncomputable section
open Complex Filter Set Metric Asymptotics
open scoped Topology
set_option backward.isDefEq.respectTransparency false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem analytic_flat_isBigO_norm_sq {omega : E → ℂ}
    (homega : AnalyticAt ℂ omega 0) (hzero : omega 0 = 0)
    (hflat : fderiv ℂ omega 0 = 0) :
    omega =O[𝓝 0] (fun v : E => ‖v‖^2) := by
  obtain ⟨p,hp⟩ := homega
  have h1 (v : E) : p 1 (fun _ => v) = 0 := by
    have hh := congrArg (fun L : E →L[ℂ] ℂ => L v) (hp.fderiv_eq.symm.trans hflat)
    have hv : Fin.snoc (0 : Fin 0 → E) v = (fun _ : Fin 1 => v) := by
      ext i
      fin_cases i
      rfl
    simpa only [continuousMultilinearCurryFin1_apply,hv,zero_apply] using hh
  have hsum (v : E) : p.partialSum 2 v = 0 := by
    simp [FormalMultilinearSeries.partialSum,Finset.sum_range_succ,hp.coeff_zero,hzero,h1]
  simpa only [zero_add,hsum,sub_zero] using hp.isBigO_sub_partialSum_pow 2

omit [NormedSpace ℂ E] in
theorem collision_weight_on_quadratic_graph {omega : E → ℂ}
    (homega : omega =O[𝓝 0] (fun v : E => ‖v‖^2)) :
    (fun v : E => collisionRemainderWeight (omega v,v)) =O[𝓝 0]
      (fun v : E => ‖v‖^3) := by
  obtain ⟨A,hA,hAb⟩ := homega.exists_pos
  apply IsBigO.of_bound (A^2+A+1)
  filter_upwards [hAb.bound,Metric.ball_mem_nhds (0 : E) zero_lt_one] with v hv hsmall
  have hv' : ‖omega v‖ ≤ A*‖v‖^2 := by
    simpa only [Real.norm_eq_abs,abs_pow,abs_norm] using hv
  have hsmall' : ‖v‖ ≤ 1 := by
    exact (show ‖v‖ < 1 by simpa only [Metric.mem_ball,dist_zero_right] using hsmall).le
  have h1 : ‖omega v‖^2 ≤ A^2*‖v‖^3 := by
    calc
      _ ≤ (A*‖v‖^2)^2 := pow_le_pow_left₀ (norm_nonneg _) hv' 2
      _ = A^2*‖v‖^3*‖v‖ := by ring
      _ ≤ A^2*‖v‖^3*1 := mul_le_mul_of_nonneg_left hsmall' (by positivity)
      _ = A^2*‖v‖^3 := mul_one _
  have h2 : ‖omega v‖*‖v‖ ≤ A*‖v‖^3 := by
    calc
      _ ≤ (A*‖v‖^2)*‖v‖ := mul_le_mul_of_nonneg_right hv' (norm_nonneg _)
      _ = A*‖v‖^3 := by ring
  simp only [collisionRemainderWeight,Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ ‖omega v‖^2+‖omega v‖*‖v‖+‖v‖^3),
    abs_pow,abs_norm]
  nlinarith

theorem collision_zero_graph_cubic_error {D : ℂ × E → ℂ} {Q omega : E → ℂ} {d h : ℂ}
    (hd : d ≠ 0) (homega : AnalyticAt ℂ omega 0) (hzero : omega 0 = 0)
    (hflat : fderiv ℂ omega 0 = 0)
    (hroot : ∀ᶠ v in 𝓝 (0 : E), D (omega v,v) = 0)
    (hR : (fun p : ℂ × E => D p-d*p.1-h*Q p.2) =O[𝓝 0]
      collisionRemainderWeight) :
    (fun v : E => omega v+(h/d)*Q v) =O[𝓝 0] (fun v : E => ‖v‖^3) := by
  have ht : Tendsto (fun v : E => (omega v,v)) (𝓝 0) (𝓝 0) := by
    simpa only [hzero,id_eq,Prod.zero_eq_mk] using
      homega.continuousAt.tendsto.prodMk_nhds tendsto_id
  have hb := (hR.comp_tendsto ht).trans
    (collision_weight_on_quadratic_graph (analytic_flat_isBigO_norm_sq homega hzero hflat))
  have hb' := hb.const_mul_left (-d⁻¹)
  apply hb'.congr' _ (Filter.EventuallyEq.refl _ _)
  filter_upwards [hroot] with v hv
  simp only [Function.comp_def,hv,zero_sub]
  field_simp
  ring

theorem collision_preparation_with_cubic_error [CompleteSpace E]
    {D : ℂ × E → ℂ} {Q : E → ℂ} {d h : ℂ}
    (hD : AnalyticAt ℂ D (0,0)) (hd : d ≠ 0)
    (hQ : Q =O[𝓝 0] (fun v : E => ‖v‖^2))
    (hR : (fun p : ℂ × E => D p-d*p.1-h*Q p.2) =O[𝓝 0]
      collisionRemainderWeight) :
    ∃ (omega : E → ℂ) (U : ℂ × E → ℂ),
      AnalyticAt ℂ omega 0 ∧ omega 0 = 0 ∧ fderiv ℂ omega 0 = 0 ∧
      (fun v : E => omega v+(h/d)*Q v) =O[𝓝 0] (fun v : E => ‖v‖^3) ∧
      AnalyticAt ℂ U (0,0) ∧ U (0,0) = d ∧
      (∀ᶠ p in 𝓝 ((0 : ℂ),(0 : E)), U p ≠ 0) ∧
      (∀ᶠ p in 𝓝 ((0 : ℂ),(0 : E)), D p = (p.1-omega p.2)*U p) := by
  obtain ⟨omega,U,homega,hzero,hflat,hU,hU0,hUne,hfactor⟩ :=
    collision_analytic_factorization hD hd hQ hR
  have hcurve : Tendsto (fun v : E => (omega v,v)) (𝓝 0) (𝓝 ((0 : ℂ),(0 : E))) := by
    simpa only [hzero,id_eq] using homega.continuousAt.tendsto.prodMk_nhds tendsto_id
  have hroot : ∀ᶠ v in 𝓝 (0 : E), D (omega v,v) = 0 := by
    filter_upwards [hcurve.eventually hfactor] with v hv
    simpa only [sub_self,zero_mul,Prod.fst,Prod.snd] using hv
  exact ⟨omega,U,homega,hzero,hflat,
    collision_zero_graph_cubic_error hd homega hzero hflat hroot hR,hU,hU0,hUne,hfactor⟩

end
end BoundaryJets.Appendix


namespace BoundaryJets.Appendix
noncomputable section
open Complex Filter Set Asymptotics
open scoped Topology
open IsingBulk.Anisotropic.NegativeNormalForm
set_option backward.isDefEq.respectTransparency false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem coordinateHadamard_axis_value (f : E × ℂ → ℂ) (a : E) :
    coordinateHadamard f (a,0) = fderiv ℂ f (a,0) (0,1) := by
  simp [coordinateHadamard]

theorem coordinateHadamard_identity_axis {f : E × ℂ → ℂ} (a : E)
    (hf : AnalyticAt ℂ f (a,0)) :
    ∀ᶠ w : E × ℂ in 𝓝 (a,0),
      f w-f (w.1,0) = w.2*coordinateHadamard f w := by
  have hshift : AnalyticAt ℂ (fun w : E × ℂ => f ((a,0)+w)) 0 :=
    hf.comp_of_eq (analyticAt_const.add analyticAt_id) (by simp)
  have hh := coordinateHadamard_identity hshift
  have ht : Tendsto (fun w : E × ℂ => w-(a,0)) (𝓝 (a,0)) (𝓝 0) := by
    have hc : Continuous (fun w : E × ℂ => w-(a,0)) := continuous_id.sub continuous_const
    simpa only [sub_self] using hc.tendsto (a,0)
  filter_upwards [ht.eventually hh] with w hw
  rw [coordinateHadamard_axis_translate] at hw
  have he : (a,0)+(w-(a,0)) = w := by abel
  have he0 : (a,(0 : ℂ))+((w-(a,0)).1,(0 : ℂ)) = (w.1,0) := by
    ext <;> simp
  simpa only [he,he0,Prod.snd_sub,Prod.snd,sub_zero] using hw

def radialPullback (omega : E → ℂ) (w : E × ℂ) : ℂ := omega (w.2 • w.1)

def radialQuadraticQuotient (omega : E → ℂ) : E × ℂ → ℂ :=
  coordinateHadamard (coordinateHadamard (radialPullback omega))

theorem radialPullback_analyticAt_axis {omega : E → ℂ}
    (homega : AnalyticAt ℂ omega 0) (eta : E) :
    AnalyticAt ℂ (radialPullback omega) (eta,0) :=
  homega.comp_of_eq (analyticAt_snd.smul analyticAt_fst) (by simp)

theorem radial_first_quotient_zero_axis {omega : E → ℂ}
    (homega : AnalyticAt ℂ omega 0) (hflat : fderiv ℂ omega 0 = 0) (eta : E) :
    coordinateHadamard (radialPullback omega) (eta,0) = 0 := by
  rw [coordinateHadamard_axis_value]
  have hline : HasDerivAt (fun r : ℂ => (eta,r)) (0,1) 0 :=
    (hasDerivAt_const (0 : ℂ) eta).prodMk (hasDerivAt_id (0 : ℂ))
  have h1 := (radialPullback_analyticAt_axis homega eta).differentiableAt.hasFDerivAt.comp_hasDerivAt
    (f := fun r : ℂ => (eta,r)) (0 : ℂ) hline
  have hv : HasDerivAt (fun r : ℂ => r • eta) eta 0 := by
    simpa using (hasDerivAt_id (0 : ℂ)).smul_const eta
  have hom : HasFDerivAt omega (fderiv ℂ omega 0) ((0 : ℂ) • eta) := by
    simpa only [zero_smul] using homega.differentiableAt.hasFDerivAt
  have h2 := hom.comp_hasDerivAt
    (f := fun r : ℂ => r • eta) (0 : ℂ) hv
  have hh : HasDerivAt (fun r : ℂ => omega (r • eta)) 0 0 := by
    simpa only [Function.comp_def,hflat,zero_apply] using h2
  apply h1.unique
  exact hh

theorem radialQuadraticQuotient_analyticAt_axis {omega : E → ℂ}
    (homega : AnalyticAt ℂ omega 0) (eta : E) :
    AnalyticAt ℂ (radialQuadraticQuotient omega) (eta,0) :=
  coordinateHadamard_analyticAt_axis eta
    (coordinateHadamard_analyticAt_axis eta (radialPullback_analyticAt_axis homega eta))

theorem radialQuadraticQuotient_identity_axis {omega : E → ℂ}
    (homega : AnalyticAt ℂ omega 0) (hzero : omega 0 = 0)
    (hflat : fderiv ℂ omega 0 = 0) (eta : E) :
    ∀ᶠ w : E × ℂ in 𝓝 (eta,0),
      omega (w.2 • w.1) = w.2^2*radialQuadraticQuotient omega w := by
  have h1 := coordinateHadamard_identity_axis eta (radialPullback_analyticAt_axis homega eta)
  have h2 := coordinateHadamard_identity_axis eta
    (coordinateHadamard_analyticAt_axis eta (radialPullback_analyticAt_axis homega eta))
  filter_upwards [h1,h2] with w hw1 hw2
  have hz := radial_first_quotient_zero_axis homega hflat w.1
  have hw2' : coordinateHadamard (radialPullback omega) w =
      w.2*radialQuadraticQuotient omega w := by
    simpa only [radialQuadraticQuotient,hz,sub_zero] using hw2
  simpa only [radialPullback,zero_smul,hzero,sub_zero,hw2',pow_two,mul_assoc] using hw1

end
end BoundaryJets.Appendix


namespace BoundaryJets.Appendix
noncomputable section
open Complex Filter Set Asymptotics
open scoped Topology
set_option backward.isDefEq.respectTransparency false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem radialQuadraticQuotient_center {omega Q : E → ℂ} {c : ℂ}
    (homega : AnalyticAt ℂ omega 0) (hzero : omega 0 = 0)
    (hflat : fderiv ℂ omega 0 = 0)
    (hQ : ∀ (r : ℂ) (v : E), Q (r • v) = r^2*Q v)
    (herr : (fun v : E => omega v+c*Q v) =O[𝓝 0] (fun v : E => ‖v‖^3))
    (eta : E) : radialQuadraticQuotient omega (eta,0) = -c*Q eta := by
  have ht : Tendsto (fun r : ℂ => r • eta) (𝓝 0) (𝓝 0) := by
    have hc : Continuous (fun r : ℂ => r • eta) := continuous_id.smul continuous_const
    simpa only [zero_smul] using hc.tendsto 0
  have hnorm : (fun r : ℂ => ‖r • eta‖^3) =O[𝓝 0] (fun r : ℂ => r^3) := by
    apply IsBigO.of_bound (‖eta‖^3)
    filter_upwards [] with r
    simp only [norm_smul,Real.norm_eq_abs,abs_pow,abs_mul,abs_norm,norm_pow,mul_pow]
    exact le_of_eq (mul_comm _ _)
  have hr : (fun r : ℂ => omega (r • eta)+c*Q (r • eta)) =O[𝓝 0]
      (fun r : ℂ => r^3) := (herr.comp_tendsto ht).trans hnorm
  have haxis : Tendsto (fun r : ℂ => (eta,r)) (𝓝 0) (𝓝 (eta,0)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have he : (fun r : ℂ => omega (r • eta)+c*Q (r • eta)) =ᶠ[𝓝 0]
      (fun r : ℂ => r^2*(radialQuadraticQuotient omega (eta,r)+c*Q eta)) := by
    filter_upwards [haxis.eventually (radialQuadraticQuotient_identity_axis homega hzero hflat eta)]
      with r hr
    rw [hr,hQ]
    ring
  have hm : (fun r : ℂ => r^2*(radialQuadraticQuotient omega (eta,r)+c*Q eta))
      =O[𝓝[≠] 0] (fun r : ℂ => r^3) :=
    (hr.congr' he (Filter.EventuallyEq.refl _ _)).mono nhdsWithin_le_nhds
  have hn : ∀ᶠ r : ℂ in 𝓝[≠] 0, r^2 ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact pow_ne_zero _ (by simpa only [mem_compl_iff,mem_singleton_iff] using hr)
  have hg := (isBigO_mul_iff_isBigO_div hn).mp hm
  have hdiv : (fun r : ℂ => r^3/r^2) =ᶠ[𝓝[≠] 0] (fun r : ℂ => r) := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hr' : r ≠ 0 := by simpa only [mem_compl_iff,mem_singleton_iff] using hr
    field_simp
  have hg' : (fun r : ℂ => radialQuadraticQuotient omega (eta,r)+c*Q eta)
      =O[𝓝[≠] 0] (fun r : ℂ => r) := hg.congr' (Filter.EventuallyEq.refl _ _) hdiv
  have hlimit : Tendsto (fun r : ℂ => radialQuadraticQuotient omega (eta,r)+c*Q eta)
      (𝓝[≠] 0) (𝓝 0) := hg'.trans_tendsto nhdsWithin_le_nhds
  have hcont : Tendsto (fun r : ℂ => radialQuadraticQuotient omega (eta,r)+c*Q eta)
      (𝓝[≠] 0) (𝓝 (radialQuadraticQuotient omega (eta,0)+c*Q eta)) := by
    have hc0 : Tendsto (fun r : ℂ => radialQuadraticQuotient omega (eta,r)+c*Q eta)
        (𝓝 0) (𝓝 (radialQuadraticQuotient omega (eta,0)+c*Q eta)) := by
      have hc := (radialQuadraticQuotient_analyticAt_axis homega eta).continuousAt.tendsto.comp haxis
      exact hc.add_const (c*Q eta)
    exact hc0.mono_left nhdsWithin_le_nhds
  have hz := tendsto_nhds_unique hcont hlimit
  linear_combination hz

end
end BoundaryJets.Appendix


namespace BoundaryJets.Appendix
noncomputable section
open Complex Filter Set Metric Asymptotics
open scoped Topology
set_option backward.isDefEq.respectTransparency false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

def normalizedRadialSquare (omega : E → ℂ) (c : ℂ) (w : E × ℂ) : ℂ :=
  -radialQuadraticQuotient omega w/c

def radialStraightening (omega : E → ℂ) (c : ℂ) (w : E × ℂ) : ℂ :=
  w.2*Complex.sqrt (normalizedRadialSquare omega c w)

theorem principal_sqrt_analyticAt_one : AnalyticAt ℂ Complex.sqrt 1 := by
  apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
  filter_upwards [Complex.isOpen_slitPlane.mem_nhds Complex.one_mem_slitPlane] with z hz
  exact Complex.differentiableAt_sqrt hz

theorem normalizedRadialSquare_analyticAt_axis {omega : E → ℂ} (c : ℂ)
    (homega : AnalyticAt ℂ omega 0) (eta : E) :
    AnalyticAt ℂ (normalizedRadialSquare omega c) (eta,0) :=
  (radialQuadraticQuotient_analyticAt_axis homega eta).neg.div_const

theorem normalizedRadialSquare_center {omega Q : E → ℂ} {c : ℂ} (hc : c ≠ 0)
    (homega : AnalyticAt ℂ omega 0) (hzero : omega 0 = 0)
    (hflat : fderiv ℂ omega 0 = 0)
    (hQ : ∀ (r : ℂ) (v : E), Q (r • v) = r^2*Q v)
    (herr : (fun v : E => omega v+c*Q v) =O[𝓝 0] (fun v : E => ‖v‖^3))
    {eta : E} (heta : Q eta = 1) : normalizedRadialSquare omega c (eta,0) = 1 := by
  simp only [normalizedRadialSquare,radialQuadraticQuotient_center homega hzero hflat hQ herr,
    heta,mul_one,neg_neg,div_self hc]

theorem radialStraightening_analyticAt_axis {omega : E → ℂ} {c : ℂ}
    (homega : AnalyticAt ℂ omega 0) {eta : E}
    (hcenter : normalizedRadialSquare omega c (eta,0) = 1) :
    AnalyticAt ℂ (radialStraightening omega c) (eta,0) :=
  analyticAt_snd.mul (principal_sqrt_analyticAt_one.comp_of_eq
    (normalizedRadialSquare_analyticAt_axis c homega eta) hcenter)

@[simp] theorem radialStraightening_axis (omega : E → ℂ) (c : ℂ) (eta : E) :
    radialStraightening omega c (eta,0) = 0 := by simp [radialStraightening]

theorem radialStraightening_hasDerivAt_axis {omega : E → ℂ} {c : ℂ}
    (homega : AnalyticAt ℂ omega 0) {eta : E}
    (hcenter : normalizedRadialSquare omega c (eta,0) = 1) :
    HasDerivAt (fun r : ℂ => radialStraightening omega c (eta,r)) 1 0 := by
  have hs := (principal_sqrt_analyticAt_one.comp_of_eq
    (normalizedRadialSquare_analyticAt_axis c homega eta) hcenter).curry_right.differentiableAt.hasDerivAt
  have hh := (hasDerivAt_id (0 : ℂ)).mul hs
  simpa only [radialStraightening,Pi.mul_def,Function.comp_def,id_eq,hcenter,
    Complex.sqrt_one,one_mul,zero_mul,add_zero] using hh

theorem radialStraightening_quadratic_identity {omega : E → ℂ} {c : ℂ} (hc : c ≠ 0)
    (homega : AnalyticAt ℂ omega 0) (hzero : omega 0 = 0)
    (hflat : fderiv ℂ omega 0 = 0) (eta : E) :
    ∀ᶠ w : E × ℂ in 𝓝 (eta,0),
      omega (w.2 • w.1) = -c*(radialStraightening omega c w)^2 := by
  filter_upwards [radialQuadraticQuotient_identity_axis homega hzero hflat eta] with w hw
  rw [hw,radialStraightening,mul_pow]
  have hs (z : ℂ) : Complex.sqrt z^2 = z :=
    Complex.cpow_nat_inv_pow z (n := 2) (by decide)
  rw [hs,normalizedRadialSquare]
  field_simp

omit [NormedSpace ℂ E] in
theorem compact_axis_uniform {K : Set E} (hK : IsCompact K) {P : E × ℂ → Prop}
    (hP : ∀ eta ∈ K, ∀ᶠ w : E × ℂ in 𝓝 (eta,0), P w) :
    ∃ U : Set E, IsOpen U ∧ K ⊆ U ∧ ∃ r : ℝ, 0 < r ∧
      ∀ eta ∈ U, ∀ z : ℂ, ‖z‖ < r → P (eta,z) := by
  have hp : {w : E × ℂ | P w} ∈ (𝓝ˢ K) ×ˢ (𝓝 (0 : ℂ)) := by
    apply hK.mem_nhdsSet_prod_of_forall
    intro eta heta
    rw [← nhds_prod_eq]
    exact hP eta heta
  obtain ⟨U,hU,V,hV,hUV⟩ := Filter.mem_prod_iff.mp hp
  obtain ⟨U0,hU0,hKU0,hU0U⟩ := mem_nhdsSet_iff_exists.mp hU
  obtain ⟨r,hr,hVr⟩ := Metric.mem_nhds_iff.mp hV
  refine ⟨U0,hU0,hKU0,r,hr,?_⟩
  intro eta heta z hz
  exact hUV ⟨hU0U heta,hVr (by simpa only [mem_ball,dist_zero_right] using hz)⟩

end
end BoundaryJets.Appendix


namespace BoundaryJets.Appendix
noncomputable section
open Complex Filter Set Metric Asymptotics
open scoped Topology
set_option backward.isDefEq.respectTransparency false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

def scalarCoordinateSlope (F : E × ℂ → ℂ) (w : E × ℂ) : ℂ :=
  fderiv ℂ F w (0,1)

theorem scalarCoordinateSlope_analyticAt {F : E × ℂ → ℂ} {w : E × ℂ}
    (hF : AnalyticAt ℂ F w) : AnalyticAt ℂ (scalarCoordinateSlope F) w := by
  let L : ((E × ℂ) →L[ℂ] ℂ) →L[ℂ] ℂ := ContinuousLinearMap.apply ℂ ℂ (0,1)
  exact (L.analyticAt _).comp hF.fderiv

theorem scalarCoordinateSlope_eq_deriv {F : E × ℂ → ℂ} {w : E × ℂ}
    (hF : AnalyticAt ℂ F w) :
    scalarCoordinateSlope F w = deriv (fun r : ℂ => F (w.1,r)) w.2 := by
  have hline : HasDerivAt (fun r : ℂ => (w.1,r)) (0,1) w.2 :=
    (hasDerivAt_const w.2 w.1).prodMk (hasDerivAt_id w.2)
  have hh := hF.differentiableAt.hasFDerivAt.comp_hasDerivAt
    (f := fun r : ℂ => (w.1,r)) w.2 hline
  exact hh.deriv.symm

theorem uniform_radial_straightening {omega Q : E → ℂ} {c : ℂ} (hc : c ≠ 0)
    (homega : AnalyticAt ℂ omega 0) (hzero : omega 0 = 0)
    (hflat : fderiv ℂ omega 0 = 0)
    (hQ : ∀ (r : ℂ) (v : E), Q (r • v) = r^2*Q v)
    (herr : (fun v : E => omega v+c*Q v) =O[𝓝 0] (fun v : E => ‖v‖^3))
    {K : Set E} (hK : IsCompact K) (hKQ : ∀ eta ∈ K, Q eta = 1)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∃ U : Set E, IsOpen U ∧ K ⊆ U ∧ ∃ r : ℝ, 0 < r ∧
      ∀ eta ∈ U, ∀ z : ℂ, ‖z‖ < r →
        AnalyticAt ℂ (radialStraightening omega c) (eta,z) ∧
        ‖scalarCoordinateSlope (radialStraightening omega c) (eta,z)-1‖ < 1/4 ∧
        ‖Complex.sqrt (normalizedRadialSquare omega c (eta,z))-1‖ < epsilon ∧
        omega (z • eta) = -c*(radialStraightening omega c (eta,z))^2 := by
  apply compact_axis_uniform hK (P := fun w : E × ℂ =>
    AnalyticAt ℂ (radialStraightening omega c) w ∧
    ‖scalarCoordinateSlope (radialStraightening omega c) w-1‖ < 1/4 ∧
    ‖Complex.sqrt (normalizedRadialSquare omega c w)-1‖ < epsilon ∧
    omega (w.2 • w.1) = -c*(radialStraightening omega c w)^2)
  intro eta heta
  have hcenter := normalizedRadialSquare_center hc homega hzero hflat hQ herr (hKQ eta heta)
  have hF := radialStraightening_analyticAt_axis homega hcenter
  have hs := scalarCoordinateSlope_analyticAt hF
  have hs0 : scalarCoordinateSlope (radialStraightening omega c) (eta,0) = 1 := by
    rw [scalarCoordinateSlope_eq_deriv hF]
    exact (radialStraightening_hasDerivAt_axis homega hcenter).deriv
  have hsb : ∀ᶠ w : E × ℂ in 𝓝 (eta,0),
      ‖scalarCoordinateSlope (radialStraightening omega c) w-1‖ < 1/4 := by
    have hh := hs.continuousAt.preimage_mem_nhds
      (Metric.ball_mem_nhds (scalarCoordinateSlope (radialStraightening omega c) (eta,0))
        (by norm_num : (0 : ℝ) < 1/4))
    filter_upwards [hh] with w hw
    simpa only [mem_ball,dist_eq_norm,hs0,mem_preimage] using hw
  have hroot := principal_sqrt_analyticAt_one.comp_of_eq
    (normalizedRadialSquare_analyticAt_axis c homega eta) hcenter
  have hr0 : Complex.sqrt (normalizedRadialSquare omega c (eta,0)) = 1 := by
    rw [hcenter,Complex.sqrt_one]
  have hrb : ∀ᶠ w : E × ℂ in 𝓝 (eta,0),
      ‖Complex.sqrt (normalizedRadialSquare omega c w)-1‖ < epsilon := by
    have hh := hroot.continuousAt.preimage_mem_nhds
      (Metric.ball_mem_nhds (Complex.sqrt (normalizedRadialSquare omega c (eta,0))) hepsilon)
    filter_upwards [hh] with w hw
    simpa only [mem_ball,dist_eq_norm,hr0,mem_preimage,Function.comp_def] using hw
  exact hF.eventually_analyticAt.and
    (hsb.and (hrb.and (radialStraightening_quadratic_identity hc homega hzero hflat eta)))

end
end BoundaryJets.Appendix


namespace BoundaryJets.Appendix
noncomputable section
open Complex Set Metric
set_option backward.isDefEq.respectTransparency false

theorem scalar_disk_approximates_identity {f : ℂ → ℂ} {R : ℝ}
    (hf : ∀ z ∈ ball (0 : ℂ) R, DifferentiableAt ℂ f z)
    (hb : ∀ z ∈ ball (0 : ℂ) R, ‖deriv f z-1‖ ≤ 1/4) :
    ApproximatesLinearOn f (ContinuousLinearEquiv.refl ℂ ℂ : ℂ →L[ℂ] ℂ)
      (ball 0 R) (1/4 : NNReal) := by
  have hLip : LipschitzOnWith (1/4 : NNReal) (fun z : ℂ => f z-z) (ball 0 R) := by
    apply (convex_ball (0 : ℂ) R).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
      (fun z hz => ((hf z hz).hasDerivAt.sub (hasDerivAt_id z)).hasDerivWithinAt)
    intro z hz
    exact_mod_cast hb z hz
  exact hLip.approximatesLinearOn

theorem scalar_disk_injOn {f : ℂ → ℂ} {R : ℝ}
    (hf : ∀ z ∈ ball (0 : ℂ) R, DifferentiableAt ℂ f z)
    (hb : ∀ z ∈ ball (0 : ℂ) R, ‖deriv f z-1‖ ≤ 1/4) :
    InjOn f (ball 0 R) := by
  apply (scalar_disk_approximates_identity hf hb).injOn
  right
  norm_num

theorem scalar_disk_small_target {f : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hf : ∀ z ∈ ball (0 : ℂ) R, DifferentiableAt ℂ f z)
    (hb : ∀ z ∈ ball (0 : ℂ) R, ‖deriv f z-1‖ ≤ 1/4) (hf0 : f 0 = 0)
    {w : ℂ} (hw : ‖w‖ < R/4) :
    ∃ z ∈ ball (0 : ℂ) R, f z = w := by
  have ha := scalar_disk_approximates_identity hf hb
  have hs := ha.surjOn_closedBall_of_nonlinearRightInverse
    (ContinuousLinearEquiv.refl ℂ ℂ).toNonlinearRightInverse
    (by positivity : 0 ≤ R/2)
    (closedBall_subset_ball (by linarith : R/2 < R))
  have hw' : w ∈ closedBall (f 0)
      (((((ContinuousLinearEquiv.refl ℂ ℂ).toNonlinearRightInverse).nnnorm : ℝ)⁻¹-
        ((1/4 : NNReal) : ℝ))*(R/2)) := by
    rw [mem_closedBall,dist_eq_norm,hf0,sub_zero]
    change ‖w‖ ≤ (‖ContinuousLinearMap.id ℂ ℂ‖⁻¹-1/4)*(R/2)
    rw [ContinuousLinearMap.norm_id,inv_one]
    linarith
  obtain ⟨z,hz,hzw⟩ := hs hw'
  exact ⟨z,closedBall_subset_ball (by linarith : R/2 < R) hz,hzw⟩

end
end BoundaryJets.Appendix


namespace BoundaryJets.Appendix
noncomputable section
open Complex Filter Set Metric
open scoped Topology
set_option backward.isDefEq.respectTransparency false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

def commonScalarInverse (F : E × ℂ → ℂ) (R : ℝ) (w : E × ℂ) : ℂ :=
  Function.invFunOn (fun z : ℂ => F (w.1,z)) (ball 0 R) w.2

theorem commonScalarInverse_right {F : E × ℂ → ℂ} {U : Set E} {R : ℝ} (hR : 0 < R)
    (hF : ∀ eta ∈ U, ∀ z : ℂ, ‖z‖ < R → AnalyticAt ℂ F (eta,z))
    (hb : ∀ eta ∈ U, ∀ z : ℂ, ‖z‖ < R → ‖scalarCoordinateSlope F (eta,z)-1‖ ≤ 1/4)
    (hF0 : ∀ eta ∈ U, F (eta,0) = 0) {w : E × ℂ}
    (heta : w.1 ∈ U) (hw : ‖w.2‖ < R/4) :
    commonScalarInverse F R w ∈ ball 0 R ∧ F (w.1,commonScalarInverse F R w) = w.2 := by
  have hd (z : ℂ) (hz : z ∈ ball (0 : ℂ) R) :
      DifferentiableAt ℂ (fun z : ℂ => F (w.1,z)) z :=
    (hF w.1 heta z (by simpa only [mem_ball,dist_zero_right] using hz)).curry_right.differentiableAt
  have hb' (z : ℂ) (hz : z ∈ ball (0 : ℂ) R) :
      ‖deriv (fun z : ℂ => F (w.1,z)) z-1‖ ≤ 1/4 := by
    have hz' : ‖z‖ < R := by simpa only [mem_ball,dist_zero_right] using hz
    simpa only [scalarCoordinateSlope_eq_deriv (hF w.1 heta z hz')] using hb w.1 heta z hz'
  exact Function.invFunOn_pos (scalar_disk_small_target hR hd hb' (hF0 w.1 heta) hw)

theorem commonScalarInverse_analyticAt [CompleteSpace E]
    {F : E × ℂ → ℂ} {U : Set E} {R : ℝ} (hU : IsOpen U) (hR : 0 < R)
    (hF : ∀ eta ∈ U, ∀ z : ℂ, ‖z‖ < R → AnalyticAt ℂ F (eta,z))
    (hb : ∀ eta ∈ U, ∀ z : ℂ, ‖z‖ < R → ‖scalarCoordinateSlope F (eta,z)-1‖ ≤ 1/4)
    (hF0 : ∀ eta ∈ U, F (eta,0) = 0) {a : E × ℂ}
    (ha : a.1 ∈ U) (ha2 : ‖a.2‖ < R/4) :
    AnalyticAt ℂ (commonScalarInverse F R) a := by
  let b := commonScalarInverse F R a
  obtain ⟨hbR,hFab⟩ := commonScalarInverse_right hR hF hb hF0 ha ha2
  have hbR' : ‖b‖ < R := by simpa only [b,mem_ball,dist_zero_right] using hbR
  let G : (E × ℂ) × ℂ → ℂ := fun w => F (w.1.1,w.2)-w.1.2
  have hG : AnalyticAt ℂ G (a,b) :=
    ((hF a.1 ha b hbR').comp
      (f := fun w : (E × ℂ) × ℂ => (w.1.1,w.2))
      ((analyticAt_fst.comp analyticAt_fst).prod analyticAt_snd)).sub
        (analyticAt_snd.comp analyticAt_fst)
  have hG0 : G (a,b) = 0 := by simp only [G,hFab,sub_self,b]
  have hGder : deriv (fun z : ℂ => G (a,z)) b ≠ 0 := by
    rw [show (fun z : ℂ => G (a,z)) = (fun z : ℂ => F (a.1,z)-a.2) by rfl,
      deriv_sub_const]
    have hbound := hb a.1 ha b hbR'
    rw [scalarCoordinateSlope_eq_deriv (hF a.1 ha b hbR')] at hbound
    intro hz
    rw [hz,zero_sub,norm_neg,norm_one] at hbound
    norm_num at hbound
  obtain ⟨psi,hpsi,hpsia,hgraph⟩ :=
    BoundaryJets.Differential.exists_analytic_implicit_branch hG hG0 hGder
  have hcurve : Tendsto (fun w : E × ℂ => (w,psi w)) (𝓝 a) (𝓝 (a,b)) := by
    simpa only [id_eq,hpsia] using tendsto_id.prodMk_nhds hpsi.continuousAt.tendsto
  have hpsiroot : ∀ᶠ w : E × ℂ in 𝓝 a, F (w.1,psi w) = w.2 := by
    filter_upwards [hcurve.eventually hgraph] with w hw
    exact sub_eq_zero.mp (hw.mpr rfl)
  have hpsiball : ∀ᶠ w : E × ℂ in 𝓝 a, psi w ∈ ball 0 R := by
    apply hpsi.continuousAt.preimage_mem_nhds
    apply isOpen_ball.mem_nhds
    simpa only [hpsia] using hbR
  have hlocal : ∀ᶠ w : E × ℂ in 𝓝 a, w ∈ U ×ˢ ball (0 : ℂ) (R/4) :=
    (hU.prod isOpen_ball).mem_nhds ⟨ha,by simpa only [mem_ball,dist_zero_right] using ha2⟩
  apply hpsi.congr
  filter_upwards [hpsiroot,hpsiball,hlocal] with w hroot hball hw
  obtain ⟨hmem,heq⟩ := commonScalarInverse_right hR hF hb hF0 hw.1
    (by simpa only [mem_ball,dist_zero_right] using hw.2)
  have hd (z : ℂ) (hz : z ∈ ball (0 : ℂ) R) :
      DifferentiableAt ℂ (fun z : ℂ => F (w.1,z)) z :=
    (hF w.1 hw.1 z (by simpa only [mem_ball,dist_zero_right] using hz)).curry_right.differentiableAt
  have hb' (z : ℂ) (hz : z ∈ ball (0 : ℂ) R) :
      ‖deriv (fun z : ℂ => F (w.1,z)) z-1‖ ≤ 1/4 := by
    have hz' : ‖z‖ < R := by simpa only [mem_ball,dist_zero_right] using hz
    simpa only [scalarCoordinateSlope_eq_deriv (hF w.1 hw.1 z hz')] using hb w.1 hw.1 z hz'
  exact ((scalar_disk_injOn hd hb') hmem hball (heq.trans hroot.symm)).symm

end
end BoundaryJets.Appendix

