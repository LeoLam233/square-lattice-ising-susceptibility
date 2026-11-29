import IsingCommon.ISOGraphCube

/-! Successively deform each physical site angle, with all other
angles free on their true sweeps. Normalize by the same real cube
measure, keeping the full product of complex Jacobians. -/
namespace LinIsing.ISO
noncomputable section
open Set Filter Complex Metric MeasureTheory
open scoped Topology BigOperators Interval

def coordinatePeriodic {n : ℕ} (F : (Fin n → ℂ) → ℂ) : Prop :=
  ∀ u w, (∀ i, w i=u i ∨ w i=u i+((2*Real.pi:ℝ):ℂ)) → F w=F u

private theorem periodic_snoc_left {n : ℕ} {F : (Fin (n+1) → ℂ) → ℂ} (hp : coordinatePeriodic F) (z : ℂ) :
    coordinatePeriodic (fun q : Fin n → ℂ => F (Fin.snoc q z)) := by
  intro u w hw
  apply hp
  rw [Fin.forall_iff_castSucc]
  exact ⟨by simp,fun i => by simpa using hw i⟩

private theorem periodic_snoc_right {n : ℕ} {F : (Fin (n+1) → ℂ) → ℂ} (hp : coordinatePeriodic F) (w : Fin n → ℂ) :
    Function.Periodic (fun z : ℂ => F (Fin.snoc w z)) ((2*Real.pi:ℝ):ℂ) := by
  intro z; apply hp
  rw [Fin.forall_iff_castSucc]
  exact ⟨by simp,fun _ => by simp⟩

theorem cube_time_swap_integrable {m : ℕ} {H : ℝ × (Fin m → ℝ) → ℂ}
    (h : IntegrableOn H (angleWindow ×ˢ angularCube m) volume) :
    (∫ t in angleWindow, ∫ r in angularCube m,H (t,r))=∫ r in angularCube m, ∫ t in angleWindow,H (t,r) := by
  rw [Measure.volume_eq_prod,IntegrableOn,←Measure.prod_restrict] at h
  exact integral_integral_swap h

private theorem real_snoc_angles {m : ℕ} (r : Fin m → ℝ) (t : ℝ) :
    complexAngles (Fin.snoc r t)=Fin.snoc (complexAngles r) (t:ℂ) := by
  funext i; refine Fin.lastCases ?_ (fun k => ?_) i <;> simp [complexAngles]

theorem product_graph_stokes {x c v : ℝ} (hx : 0<x) (h2 : x<2) (hv : 0≤v) (n : ℕ) :
    ∀ F : (Fin n → ℂ) → ℂ, AnalyticOnNhd ℂ F (graphPolycylinder n x c v) → coordinatePeriodic F →
      graphCubature x c v F=∫ r in angularCube n,F (complexAngles r) := by
  induction n with
  | zero =>
    intro F _ _
    have hset : angularCube 0=univ := by ext q; simp [angularCube]
    rw [graphCubature,hset,setIntegral_univ,setIntegral_univ,Measure.volume_pi_eq_dirac (0:Fin 0 → ℝ),integral_dirac,integral_dirac]
    simp only [graphJacobian,Fin.prod_univ_zero,one_mul]; exact congrArg F (Subsingleton.elim _ _)
  | succ m ih =>
    intro F hF hp
    let D := angleWindow ×ˢ angularCube m
    let Q := fun u : ℝ × (Fin m → ℝ) => (Fin.snoc (complexAngles u.2) (deformedAngle x u.1 c v) : Fin (m+1) → ℂ)
    let R := fun u : ℝ × (Fin m → ℝ) => (Fin.snoc (complexAngles u.2) (u.1:ℂ) : Fin (m+1) → ℂ)
    have hdc := deformedAngle_continuous c v hx h2
    have hQc : Continuous Q := by
      apply continuous_pi; intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa only [Q,Fin.snoc_last,Function.comp_def] using hdc.comp continuous_fst
      · simp only [Q,Fin.snoc_castSucc,complexAngles]; fun_prop
    have hRc : Continuous R := by
      apply continuous_pi; intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp only [R,Fin.snoc_last]; fun_prop
      · simp only [R,Fin.snoc_castSucc,complexAngles]; fun_prop
    have hGraph (t : ℝ) (ht : t∈angleWindow) : deformedAngle x t c v∈angleSweep x c v := ⟨t,ht,v,⟨hv,le_rfl⟩,rfl⟩
    have hReal (t : ℝ) (ht : t∈angleWindow) : (t:ℂ)∈angleSweep x c v := ⟨t,ht,0,⟨le_rfl,hv⟩,by simp [deformedAngle]⟩
    have hQ : MapsTo Q D (graphPolycylinder (m+1) x c v) :=
      fun u hu => snoc_graph_membership.mpr ⟨realAngles_mem hv hu.2,hGraph u.1 hu.1⟩
    have hR : MapsTo R D (graphPolycylinder (m+1) x c v) :=
      fun u hu => snoc_graph_membership.mpr ⟨realAngles_mem hv hu.2,hReal u.1 hu.1⟩
    have hI : IsCompact D := isCompact_Icc.prod (cube_compact m)
    have hQF : IntegrableOn (fun u => F (Q u)) D volume := (hF.continuousOn.comp hQc.continuousOn hQ).integrableOn_compact hI
    have hRF : IntegrableOn (fun u => F (R u)) D volume := (hF.continuousOn.comp hRc.continuousOn hR).integrableOn_compact hI
    let G := fun u : ℝ × (Fin m → ℝ) => graphVelocity x v u.1*F (Q u)
    have hG : IntegrableOn G D := hQF.bdd_mul ((graphVelocity_measurable x v).comp measurable_fst).aestronglyMeasurable
      (Eventually.of_forall fun u => graphVelocity_bound x v u.1)
    have hC0 : Continuous (complexAngles (n:=m+1)) := by unfold complexAngles; fun_prop
    have hI0 : IntegrableOn (fun r : Fin (m+1) → ℝ => F (complexAngles r)) (angularCube (m+1)) :=
      (hF.continuousOn.comp hC0.continuousOn (fun _ hr => realAngles_mem hv hr)).integrableOn_compact (cube_compact _)
    have hlast (r : Fin m → ℝ) (hr : r∈angularCube m) : (∫ t in angleWindow,G (t,r))=∫ t in angleWindow,F (R (t,r)) := by
      let f := fun z : ℂ => F (Fin.snoc (complexAngles r) z)
      have hg (s : ℝ) (hs : s∈angleWindow) (t : ℝ) (ht : t∈Icc 0 v) : AnalyticAt ℂ f (deformedAngle x s c t) := by
        let z := deformedAngle x s c t
        have hfull : AnalyticAt ℂ F (Fin.snoc (complexAngles r) z) :=
          hF _ (snoc_graph_membership.mpr ⟨realAngles_mem hv hr,⟨s,hs,t,ht,rfl⟩⟩)
        exact hfull.comp (g:=F) (f:=fun w : ℂ => (Fin.snoc (complexAngles r) w : Fin (m+1) → ℂ)) (snoc_analytic_right (complexAngles r) z)
      have h := physical_graph_line_integral hx h2 hv hg (periodic_snoc_right hp (complexAngles r))
      rw [angleWindow,integral_Icc_eq_integral_Ioc,integral_Icc_eq_integral_Ioc,
        ←intervalIntegral.integral_of_le (show -Real.pi≤Real.pi by linarith [Real.pi_pos]),
        ←intervalIntegral.integral_of_le (show -Real.pi≤Real.pi by linarith [Real.pi_pos])]
      exact h
    calc
      graphCubature x c v F = ∫ t in angleWindow, graphVelocity x v t*
        graphCubature x c v (fun q : Fin m → ℂ => F (Fin.snoc q (deformedAngle x t c v))) := graphCubature_snoc hx h2 hv F hF
      _ = ∫ t in angleWindow, ∫ r in angularCube m,G (t,r) := by
        apply setIntegral_congr_fun measurableSet_Icc
        intro t ht
        let z := deformedAngle x t c v
        have ha : AnalyticOnNhd ℂ (fun q : Fin m → ℂ => F (Fin.snoc q z)) (graphPolycylinder m x c v) := by
          intro q hq
          have hfull : AnalyticAt ℂ F (Fin.snoc q z) := hF _ (snoc_graph_membership.mpr ⟨hq,hGraph t ht⟩)
          exact hfull.comp (g:=F) (f:=fun u : Fin m → ℂ => (Fin.snoc u z : Fin (m+1) → ℂ)) (snoc_analytic_left q z)
        change graphVelocity x v t*graphCubature x c v (fun q : Fin m → ℂ => F (Fin.snoc q z))=_
        rw [ih _ ha (periodic_snoc_left hp z),←integral_const_mul]
      _ = ∫ r in angularCube m, ∫ t in angleWindow,G (t,r) := cube_time_swap_integrable hG
      _ = ∫ r in angularCube m, ∫ t in angleWindow,F (R (t,r)) := setIntegral_congr_fun (cube_compact m).measurableSet hlast
      _ = ∫ t in angleWindow, ∫ r in angularCube m,F (R (t,r)) := (cube_time_swap_integrable hRF).symm
      _ = ∫ q in angularCube (m+1),F (complexAngles q) := by
        rw [cube_integral_last_integrable _ hI0]
        simp only [real_snoc_angles,R]

end
end LinIsing.ISO
