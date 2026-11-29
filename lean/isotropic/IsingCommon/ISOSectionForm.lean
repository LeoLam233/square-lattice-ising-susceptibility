import IsingCommon.ISOConstrainedPeriod

/-! Place the actual signed bulk form on the independent complex coordinates
of its constrained period. Each integer period shift, including that of the
dependent final coordinate, preserves the complete physical density. -/
namespace LinIsing.ISO
noncomputable section
open Set Filter Complex Metric
open scoped Topology BigOperators

def sectionBulk {m : ℕ} (σ : Sign) (E : ℂ) (z : Fin m → ℂ) : ℂ :=
  liftedBulkDensity σ (E,complexSection σ z)
def independentGraph {m : ℕ} (σ : Sign) (x v : ℝ) (a : Fin m → ℝ) (i : Fin m) : ℂ :=
  periodicConstrainedGraph σ x v a i.castSucc

theorem complexSection_analytic {m : ℕ} (σ : Sign) (z : Fin m → ℂ) : AnalyticAt ℂ (complexSection σ) z := by
  apply AnalyticAt.pi
  intro i
  cases i using Fin.lastCases with
  | cast i => simp only [complexSection,Fin.snoc_castSucc]; exact (ContinuousLinearMap.proj i : (Fin m → ℂ) →L[ℂ] ℂ).analyticAt z
  | last =>
    simp only [complexSection,Fin.snoc_last]
    exact analyticAt_const.sub (Finset.analyticAt_fun_sum _ (fun i _ => (ContinuousLinearMap.proj i : (Fin m → ℂ) →L[ℂ] ℂ).analyticAt z))

theorem lifted_bulk_int_periods {n : ℕ} (σ : Sign) (E : ℂ) (z : Fin n → ℂ) (k : Fin n → ℤ) :
    liftedBulkDensity σ (E,fun i => z i+(k i:ℂ)*(2*(Real.pi:ℂ)))=liftedBulkDensity σ (E,z) := by
  have hU (i : Fin n) : transferAt (E,z i+(k i:ℂ)*(2*(Real.pi:ℂ)))=transferAt (E,z i) := by
    simp only [transferAt,Complex.cos_add_int_mul_two_pi]
  simp only [liftedBulkDensity,bulkDensity,actualPairs,pairProduct,hU,anglePoint_period_int]

theorem bulk_analytic_int_periods {n : ℕ} (σ : Sign) {E : ℂ} {z : Fin n → ℂ} (k : Fin n → ℤ)
    (h : AnalyticAt ℂ (liftedBulkDensity σ) (E,z)) :
    AnalyticAt ℂ (liftedBulkDensity σ) (E,fun i => z i+(k i:ℂ)*(2*(Real.pi:ℂ))) := by
  let u := fun i => (k i:ℂ)*(2*(Real.pi:ℂ))
  let W := (E,z+u)
  let P := fun w : ℂ × (Fin n → ℂ) => (w.1,w.2-u)
  have hP : AnalyticAt ℂ P W := analyticAt_fst.prod (analyticAt_snd.sub analyticAt_const)
  have he : P W=(E,z) := by simp [P,W]
  apply (h.comp_of_eq (f:=P) hP he).congr
  refine Eventually.of_forall (fun w => ?_)
  change liftedBulkDensity σ (w.1,w.2-u)=liftedBulkDensity σ w
  have hi := lifted_bulk_int_periods σ w.1 (w.2-u) k
  have hq : (fun i => (w.2-u) i+(k i:ℂ)*(2*(Real.pi:ℂ)))=w.2 := by funext i; change w.2 i-u i+u i=w.2 i; abel
  rw [hq] at hi; exact hi.symm

theorem section_bulk_int_periods {m : ℕ} (σ : Sign) (E : ℂ) (z : Fin m → ℂ) (k : Fin m → ℤ) :
    sectionBulk σ E (fun i => z i+(k i:ℂ)*(2*(Real.pi:ℂ)))=sectionBulk σ E z := by
  let h : Fin (m+1) → ℤ := Fin.snoc k (-∑ i,k i)
  have he : complexSection σ (fun i => z i+(k i:ℂ)*(2*(Real.pi:ℂ)))=
      fun i => complexSection σ z i+(h i:ℂ)*(2*(Real.pi:ℂ)) := by
    funext i
    cases i using Fin.lastCases with
    | cast i => simp [complexSection,h]
    | last => simp only [complexSection,h,Fin.snoc_last,Finset.sum_add_distrib,←Finset.sum_mul,Int.cast_neg,Int.cast_sum]; ring
  unfold sectionBulk
  rw [he,lifted_bulk_int_periods]

theorem positive_section_graph_analytic {m : ℕ} (σ : Sign) {x : ℝ} (hx : 0<x) (h₂ : x<2)
    (hno : ∀ θ, onGrid σ (m+1) θ → x≠1+Real.cos θ) :
    ∃ s>0, ∀ a : Fin m → ℝ, ∀ v∈Icc 0 s, ∀ y∈Ioc 0 s,
      AnalyticAt ℂ (sectionBulk (m:=m) σ (energyHeight x y)) (independentGraph σ x v a) := by
  obtain ⟨s,hs,h⟩ := physical_constrained_homotopy_analytic (Nat.succ_pos m) hx h₂ hno
  refine ⟨s,hs,?_⟩
  intro a v hv y hy
  let r := wrappedConstrainedAngles σ a
  have hf := h r (wrapped_constrained_mem σ a) v hv y hy
  choose k hk using periodic_constrained_shift σ x v a
  have hi := bulk_analytic_int_periods σ k hf
  have hq : periodicConstrainedGraph σ x v a=fun i => constrainedGraph x v r i+(k i:ℂ)*(2*(Real.pi:ℂ)) := funext hk
  rw [←hq,periodic_graph_in_section σ x v a] at hi
  exact hi.comp₂ analyticAt_const (complexSection_analytic σ _)

theorem independent_graph_continuous {m : ℕ} (σ : Sign) {x : ℝ} (hx : 0<x) (h₂ : x<2) :
    Continuous (fun t : ℝ × (Fin m → ℝ) => independentGraph σ x t.1 t.2) := by
  have hq (i : Fin (m+1)) : Continuous (fun t : ℝ × (Fin m → ℝ) => constrainedAngles σ t.2 i) := by
    cases i using Fin.lastCases with
    | cast i => simp only [constrainedAngles,Fin.snoc_castSucc]; fun_prop
    | last => simp only [constrainedAngles,Fin.snoc_last]; fun_prop
  have hf (i : Fin (m+1)) := (periodic_profile_continuous hx h₂).comp (hq i)
  have hc : Continuous (fun t : ℝ × (Fin m → ℝ) => periodicCenter σ x t.2) := by
    change Continuous (fun t : ℝ × (Fin m → ℝ) => (∑ i,periodicContourProfile x (constrainedAngles σ t.2 i))/((m+1:ℕ):ℝ))
    exact (continuous_finsetSum _ (fun i _ => hf i)).div_const _
  apply continuous_pi
  intro i
  unfold independentGraph periodicConstrainedGraph
  fun_prop (disch := assumption)

theorem actual_section_homotopy_tube {m : ℕ} (σ : Sign) {x : ℝ} (hx : 0<x) (h₂ : x<2)
    (hno : ∀ θ, onGrid σ (m+1) θ → x≠1+Real.cos θ) :
    ∃ s>0, ∀ y∈Ioc 0 s, ∃ ρ>0, ∀ t∈Icc 0 s, ∀ a∈angularCube m, ∀ z : Fin m → ℂ,
      dist z (independentGraph σ x t a)≤ρ → AnalyticAt ℂ (sectionBulk σ (energyHeight x y)) z := by
  obtain ⟨s,hs,h⟩ := positive_section_graph_analytic σ hx h₂ hno
  refine ⟨s,hs,?_⟩
  intro y hy
  let f := fun p : ℝ × (Fin m → ℝ) => independentGraph σ x p.1 p.2
  let K := f '' (Icc 0 s ×ˢ angularCube m)
  have hK : IsCompact K := (isCompact_Icc.prod (cube_compact m)).image (independent_graph_continuous σ hx h₂)
  have hU : K⊆{z | AnalyticAt ℂ (sectionBulk σ (energyHeight x y)) z} := by
    rintro _ ⟨⟨t,a⟩,⟨ht,_⟩,rfl⟩; exact h a t ht y hy
  obtain ⟨ρ,hρ,hR⟩ := hK.exists_cthickening_subset_open (isOpen_analyticAt ℂ _) hU
  exact ⟨ρ,hρ,fun t ht a ha z hz => hR (mem_cthickening_of_dist_le z _ ρ K ⟨(t,a),⟨ht,ha⟩,rfl⟩ hz)⟩

end
end LinIsing.ISO
