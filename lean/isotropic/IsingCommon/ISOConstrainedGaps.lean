import IsingCommon.ISOConstrainedPoles

/-! On the compact signed torus, all physical one- and two-body factors
stay regular along the homotopy, and the full signed bulk form is jointly
holomorphic at every positive-height point. -/
namespace LinIsing.ISO
noncomputable section
open Set Filter Complex Metric
open scoped Topology BigOperators

def liftedRootProduct {n : ℕ} (p : ℂ × (Fin n → ℂ)) : ℂ := ∏ i,transferAt (p.1,p.2 i)
def liftedBulkDenominator {n : ℕ} (σ : Sign) (p : ℂ × (Fin n → ℂ)) : ℂ := 1-signValue σ*liftedRootProduct p
def liftedBulkDensity {n : ℕ} (σ : Sign) (p : ℂ × (Fin n → ℂ)) : ℂ :=
  bulkDensity σ (fun i => transferAt (p.1,p.2 i)) p.2

theorem liftedRootProduct_analytic {n : ℕ} {p : ℂ × (Fin n → ℂ)} (hU : ∀ i,(p.1,p.2 i)∈transferDomain) :
    AnalyticAt ℂ liftedRootProduct p := by
  unfold liftedRootProduct
  apply Finset.analyticAt_fun_prod
  intro i _
  have hq := ((ContinuousLinearMap.proj i : (Fin n → ℂ) →L[ℂ] ℂ).comp (ContinuousLinearMap.snd ℂ ℂ (Fin n → ℂ))).analyticAt p
  exact (transferAt_analytic (hU i)).comp₂ analyticAt_fst hq

theorem liftedBulkDenominator_analytic {n : ℕ} (σ : Sign) {p : ℂ × (Fin n → ℂ)} (hU : ∀ i,(p.1,p.2 i)∈transferDomain) :
    AnalyticAt ℂ (liftedBulkDenominator σ) p :=
  analyticAt_const.sub (analyticAt_const.mul (liftedRootProduct_analytic hU))

theorem liftedBulkDensity_analytic {n : ℕ} (σ : Sign) {p : ℂ × (Fin n → ℂ)} (hU : ∀ i,(p.1,p.2 i)∈transferDomain)
    (hP : ∀ i j,1-transferAt (p.1,p.2 i)*transferAt (p.1,p.2 j)≠0) (hZ : liftedBulkDenominator σ p≠0) :
    AnalyticAt ℂ (liftedBulkDensity σ) p := by
  let m := fun z : ℂ × (Fin n → ℂ) => (1+signValue σ*liftedRootProduct z)/liftedBulkDenominator σ z
  have hm : AnalyticAt ℂ m p := (analyticAt_const.add (analyticAt_const.mul (liftedRootProduct_analytic hU))).div (liftedBulkDenominator_analytic σ hU) hZ
  apply (hm.mul (siteLiftDensity_analytic 0 0 hU hP)).congr
  exact Eventually.of_forall (fun z => by simp [m,liftedBulkDensity,liftedBulkDenominator,liftedRootProduct,bulkDensity,siteLiftDensity,mul_assoc])

def constrainedAngleFamily (σ : Sign) (n : ℕ) (x : ℝ) : Set GraphBase :=
  (fun t : (ℝ × ℝ) × ℝ => (t.1.1,t.1.2,t.2)) '' ((constrainedCenterFamily σ n x) ×ˢ angleWindow)

theorem constrainedAngleFamily_compact {x : ℝ} (hx : 0<x) (h₂ : x<2) (σ : Sign) (n : ℕ) :
    IsCompact (constrainedAngleFamily σ n x) :=
  ((constrainedCenterFamily_compact hx h₂ σ n).prod isCompact_Icc).image (by fun_prop)

theorem constrainedAngleFamily_admitted {n : ℕ} (hn : 0<n) {σ : Sign} {x : ℝ} (hx : 0<x) (h₂ : x<2)
    (hno : ∀ θ, onGrid σ n θ → x≠1+Real.cos θ) {p : GraphBase} (hp : p∈constrainedAngleFamily σ n x) : graphBaseAdmitted p := by
  obtain ⟨⟨_,r⟩,⟨⟨q,hq,rfl⟩,hr⟩,rfl⟩ := hp
  exact ⟨hx,h₂,constrained_center_strict hn hx h₂ hno hq,abs_le.mpr hr⟩

theorem constrainedAngleFamily_coordinate {n : ℕ} {σ : Sign} (x : ℝ) {r : Fin n → ℝ} (hr : r∈signedAngleCube σ n) (i : Fin n) :
    (x,constrainedCenter x r,r i)∈constrainedAngleFamily σ n x :=
  ⟨((x,constrainedCenter x r),r i),⟨⟨r,hr,rfl⟩,mem_univ_pi.mp hr.1 i⟩,rfl⟩

theorem physical_constrained_graph_factors {n : ℕ} (hn : 0<n) {σ : Sign} {x : ℝ} (hx : 0<x) (h₂ : x<2)
    (hno : ∀ θ, onGrid σ n θ → x≠1+Real.cos θ) :
    ∃ s>0, ∀ r∈signedAngleCube σ n, ∀ v∈Icc 0 s, ∀ y∈Icc 0 s, 0<v+y →
      (∀ i,(energyHeight x y,constrainedGraph x v r i)∈transferDomain) ∧
      (∀ i j,1-transferAt (energyHeight x y,constrainedGraph x v r i)*transferAt (energyHeight x y,constrainedGraph x v r j)≠0) := by
  obtain ⟨s,hs,h,_⟩ := physical_contour_gaps (constrainedAngleFamily_compact hx h₂ σ n)
    (fun _ hp => constrainedAngleFamily_admitted hn hx h₂ hno hp)
  refine ⟨s,hs,?_⟩
  intro r hr v hv y hy hz
  have hG (i j : Fin n) := h _ (constrainedAngleFamily_coordinate x hr i) _ (constrainedAngleFamily_coordinate x hr j) v hv y hy hz
  exact ⟨fun i => (hG i i).1,fun i j => (hG i j).2.2⟩

theorem physical_constrained_homotopy_analytic {n : ℕ} (hn : 0<n) {σ : Sign} {x : ℝ} (hx : 0<x) (h₂ : x<2)
    (hno : ∀ θ, onGrid σ n θ → x≠1+Real.cos θ) :
    ∃ s>0, ∀ r∈signedAngleCube σ n, ∀ v∈Icc 0 s, ∀ y∈Ioc 0 s,
      AnalyticAt ℂ (liftedBulkDensity σ) (energyHeight x y,constrainedGraph x v r) := by
  obtain ⟨s,hs,h⟩ := physical_constrained_graph_factors hn hx h₂ hno
  obtain ⟨d,hd,hD⟩ := constrained_pole_exclusion hn hx h₂ hno
  refine ⟨min s d,lt_min hs hd,?_⟩
  intro r hr v hv y hy
  obtain ⟨hU,hP⟩ := h r hr v ⟨hv.1,hv.2.trans (min_le_left _ _)⟩ y ⟨hy.1.le,hy.2.trans (min_le_left _ _)⟩ (by linarith [hv.1,hy.1])
  exact liftedBulkDensity_analytic σ hU hP (hD r hr v ⟨hv.1,hv.2.trans (min_le_right _ _)⟩ y ⟨hy.1,hy.2.trans (min_le_right _ _)⟩)

end
end LinIsing.ISO
