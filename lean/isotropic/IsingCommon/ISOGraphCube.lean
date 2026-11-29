import IsingCommon.ISOSiteContour
import IsingCommon.ISOMixedContour
import IsingCommon.ISOTorusResidue

/-! Cubature and integrability for the actual product graph. Its
Jacobian is the product of the genuine three-piece angular tangent
factors. No continuity is required at the two corner values. -/
namespace LinIsing.ISO
noncomputable section
open Set Filter Complex Metric MeasureTheory
open scoped Topology BigOperators Interval

def graphAngles {n : ℕ} (x c v : ℝ) (r : Fin n → ℝ) (i : Fin n) : ℂ := deformedAngle x (r i) c v
def graphJacobian {n : ℕ} (x v : ℝ) (r : Fin n → ℝ) : ℂ := ∏ i,graphVelocity x v (r i)
def angleSweep (x c v : ℝ) : Set ℂ :=
  {q | ∃ r∈angleWindow, ∃ t∈Icc 0 v, q=deformedAngle x r c t}
def graphPolycylinder (n : ℕ) (x c v : ℝ) : Set (Fin n → ℂ) := {q | ∀ i, q i∈angleSweep x c v}

def graphCubature {n : ℕ} (x c v : ℝ) (F : (Fin n → ℂ) → ℂ) : ℂ :=
  ∫ r in angularCube n, graphJacobian x v r*F (graphAngles x c v r)

theorem graphVelocity_bound (x v r : ℝ) : ‖graphVelocity x v r‖ ≤ max ‖pieceX (outerProfileSlope x) v‖ ‖pieceX 1 v‖ := by
  unfold graphVelocity profileSlope; split_ifs <;> first | exact le_max_left _ _ | exact le_max_right _ _

theorem graphVelocity_measurable (x v : ℝ) : Measurable (graphVelocity x v) := by
  have hmeas : Measurable (profileSlope x) := by
    unfold profileSlope; exact Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
      (Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const measurable_const)
  unfold graphVelocity pieceX; fun_prop (disch := assumption)

theorem graphJacobian_measurable (n : ℕ) (x v : ℝ) : Measurable (graphJacobian (n:=n) x v) := by
  unfold graphJacobian; exact Finset.measurable_fun_prod Finset.univ fun i _ => (graphVelocity_measurable x v).comp (measurable_pi_apply i)

theorem graphJacobian_bound {n : ℕ} (x v : ℝ) (r : Fin n → ℝ) :
    ‖graphJacobian x v r‖≤(max ‖pieceX (outerProfileSlope x) v‖ ‖pieceX 1 v‖)^n := by
  rw [graphJacobian,norm_prod,←Fin.prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => graphVelocity_bound x v (r i))

theorem deformedAngle_continuous (c v : ℝ) {x : ℝ} (hx : 0<x) (h2 : x<2) :
    Continuous (fun r : ℝ => deformedAngle x r c v) := by
  apply continuous_iff_continuousAt.mpr
  intro r
  have hF : ContinuousAt (contourProfile x) r :=
    (contourProfile_joint_continuousAt hx h2).comp_of_eq (g:=fun t : ℝ × ℝ => contourProfile t.1 t.2)
      (f:=fun r : ℝ => (x,r)) (by fun_prop) rfl
  unfold deformedAngle; fun_prop (disch := assumption)

theorem graphAngles_continuous (n : ℕ) (c v : ℝ) {x : ℝ} (hx : 0<x) (h2 : x<2) :
    Continuous (graphAngles (n:=n) x c v) :=
  continuous_pi fun i => (deformedAngle_continuous c v hx h2).comp (continuous_apply i)

theorem graphAngles_mem {n : ℕ} {x c v : ℝ} (hv : 0≤v) {r : Fin n → ℝ} (hr : r∈angularCube n) :
    graphAngles x c v r∈graphPolycylinder n x c v :=
  fun i => ⟨r i,hr i (mem_univ _),v,⟨hv,le_rfl⟩,rfl⟩

theorem realAngles_mem {n : ℕ} {x c v : ℝ} (hv : 0≤v) {r : Fin n → ℝ} (hr : r∈angularCube n) :
    complexAngles r∈graphPolycylinder n x c v :=
  fun i => ⟨r i,hr i (mem_univ _),0,⟨le_rfl,hv⟩,by simp [complexAngles,deformedAngle]⟩

theorem snoc_graph_membership {n : ℕ} {x c v : ℝ} {u : Fin n → ℂ} {z : ℂ} :
    Fin.snoc u z ∈ graphPolycylinder (n+1) x c v ↔ u∈graphPolycylinder n x c v ∧ z∈angleSweep x c v := by
  simp only [graphPolycylinder,mem_ofPred_eq,Fin.forall_iff_castSucc,Fin.snoc_castSucc,Fin.snoc_last,and_comm]

theorem graph_cube_integrable {n : ℕ} (c v : ℝ) {x : ℝ} (hx : 0<x) (h2 : x<2) (hv : 0≤v)
    {F : (Fin n → ℂ) → ℂ} (hF : AnalyticOnNhd ℂ F (graphPolycylinder n x c v)) :
    IntegrableOn (fun r => graphJacobian x v r*F (graphAngles x c v r)) (angularCube n) := by
  have hc : ContinuousOn (fun r : Fin n → ℝ => F (graphAngles x c v r)) (angularCube n) :=
    fun r hr => ((hF _ (graphAngles_mem hv hr)).continuousAt.comp (f:=graphAngles x c v) (graphAngles_continuous n c v hx h2).continuousAt).continuousWithinAt
  exact (hc.integrableOn_compact (cube_compact n)).bdd_mul (graphJacobian_measurable n x v).aestronglyMeasurable
    (Eventually.of_forall (graphJacobian_bound x v))

theorem cube_integral_last_integrable {m : ℕ} (G : (Fin (m+1) → ℝ) → ℂ) (hG : IntegrableOn G (angularCube (m+1))) :
    (∫ q in angularCube (m+1), G q) = ∫ t in angleWindow, ∫ a in angularCube m, G (Fin.snoc a t) := by
  let e : ℝ × (Fin m → ℝ) ≃ᵐ (Fin (m+1) → ℝ) := (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) (Fin.last m)).symm
  have hp : MeasurePreserving e := (volume_preserving_piFinSuccAbove (fun _ : Fin (m+1) => ℝ) (Fin.last m)).symm _
  have happ (z : ℝ × (Fin m → ℝ)) : e z=Fin.snoc z.2 z.1 := by
    simp [e,MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv]
  have hpre : e ⁻¹' angularCube (m+1)=angleWindow ×ˢ angularCube m := by
    ext z
    change e z∈angularCube (m+1) ↔ z.1∈angleWindow ∧ z.2∈angularCube m
    rw [happ]
    simp only [angularCube,angleWindow,mem_univ_pi,Fin.forall_iff_castSucc,Fin.snoc_last,Fin.snoc_castSucc]
  have htr := hp.setIntegral_preimage_emb e.measurableEmbedding G (angularCube (m+1))
  have hInt := (hp.integrableOn_comp_preimage e.measurableEmbedding).mpr hG
  rw [hpre,Measure.volume_eq_prod] at htr hInt
  rw [←htr]; simp_rw [happ]
  have H : IntegrableOn (fun z : ℝ × (Fin m → ℝ) => G (Fin.snoc z.2 z.1)) (angleWindow ×ˢ angularCube m) (volume.prod volume) := by
    simpa only [Function.comp_def,happ] using hInt
  exact setIntegral_prod _ H

theorem graphAngles_snoc {m : ℕ} (x c v : ℝ) (r : Fin m → ℝ) (t : ℝ) :
    graphAngles x c v (Fin.snoc r t)=Fin.snoc (graphAngles x c v r) (deformedAngle x t c v) := by
  funext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [graphAngles]

theorem graphJacobian_snoc {m : ℕ} (x v : ℝ) (r : Fin m → ℝ) (t : ℝ) :
    graphJacobian x v (Fin.snoc r t)=graphJacobian x v r*graphVelocity x v t := by
  simp [graphJacobian,Fin.prod_univ_castSucc]

theorem graphCubature_snoc {m : ℕ} {x c v : ℝ} (hx : 0<x) (h2 : x<2) (hv : 0≤v)
    (F : (Fin (m+1) → ℂ) → ℂ) (hF : AnalyticOnNhd ℂ F (graphPolycylinder (m+1) x c v)) :
    graphCubature x c v F=∫ t in angleWindow, graphVelocity x v t *
      graphCubature x c v (fun q : Fin m → ℂ => F (Fin.snoc q (deformedAngle x t c v))) := by
  unfold graphCubature
  rw [cube_integral_last_integrable _ (graph_cube_integrable c v hx h2 hv hF)]
  apply setIntegral_congr_fun measurableSet_Icc
  intro t _
  dsimp only; rw [←integral_const_mul]
  apply setIntegral_congr_fun (cube_compact m).measurableSet
  intro r _
  dsimp only; rw [graphAngles_snoc,graphJacobian_snoc]; ring

end
end LinIsing.ISO
