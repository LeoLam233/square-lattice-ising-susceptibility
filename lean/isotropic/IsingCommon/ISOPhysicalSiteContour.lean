import IsingCommon.ISOProductStokes
import IsingCommon.ISOSiteGaussian

/-! Execute the graph Stokes argument on the original full N-particle
site integrand. The continuation is fixed by its physical disk values
at positive heights, and every canceled pair remains in the integrand. -/
namespace LinIsing.ISO
noncomputable section
open Set Filter Complex Metric MeasureTheory
open scoped Topology BigOperators

def siteLiftDensity {n : ℕ} (A B : ℕ) (p : ℂ × (Fin n → ℂ)) : ℂ :=
  actualPairs (fun i => transferAt (p.1,p.2 i)) p.2 *
    ∏ i,transferAt (p.1,p.2 i)^A *anglePoint (p.2 i)^B*oneBody (transferAt (p.1,p.2 i))

def siteGraphCoefficient (n A B : ℕ) (x c v : ℝ) (E : ℂ) : ℂ :=
  ((n.factorial:ℂ)*(2*(Real.pi:ℂ))^n)⁻¹*graphCubature x c v (fun q : Fin n → ℂ => siteLiftDensity A B (E,q))

theorem siteLiftDensity_analytic {n : ℕ} (A B : ℕ) {p : ℂ × (Fin n → ℂ)}
    (hU : ∀ i,(p.1,p.2 i)∈transferDomain)
    (hP : ∀ i j,1-transferAt (p.1,p.2 i)*transferAt (p.1,p.2 j)≠0) :
    AnalyticAt ℂ (siteLiftDensity A B) p := by
  let q := fun (i : Fin n) (t : ℂ × (Fin n → ℂ)) => t.2 i
  let u := fun (i : Fin n) (t : ℂ × (Fin n → ℂ)) => transferAt (t.1,t.2 i)
  let z := fun i t => anglePoint (q i t)
  have hq (i : Fin n) : AnalyticAt ℂ (q i) p :=
    ((ContinuousLinearMap.proj i : (Fin n → ℂ) →L[ℂ] ℂ).comp (ContinuousLinearMap.snd ℂ ℂ (Fin n → ℂ))).analyticAt p
  have hu (i : Fin n) : AnalyticAt ℂ (u i) p := (transferAt_analytic (hU i)).comp₂ analyticAt_fst (hq i)
  have hz (i : Fin n) : AnalyticAt ℂ (z i) p := ((hq i).mul (analyticAt_const (v:=I))).cexp
  unfold siteLiftDensity actualPairs pairProduct
  apply AnalyticAt.mul
  · apply Finset.analyticAt_fun_prod
    intro j _
    apply Finset.analyticAt_fun_prod
    intro i _
    let k : Fin n := ⟨i.val,i.isLt.trans j.isLt⟩
    exact canceled_pair_analyticAt (hu k) (hu j) (hz k) (hz j) (exp_ne_zero _) (exp_ne_zero _) (hP k j)
  · apply Finset.analyticAt_fun_prod
    intro i _
    exact (((hu i).pow A).mul ((hz i).pow B)).mul <|
      (analyticAt_const.mul (hu i)).div (analyticAt_const.sub ((hu i).pow 2)) (by simpa only [pow_two] using hP i i)

theorem siteLiftDensity_periodic {n : ℕ} (A B : ℕ) (E : ℂ) :
    coordinatePeriodic (fun q : Fin n → ℂ => siteLiftDensity A B (E,q)) := by
  intro u w h
  have hz (i : Fin n) : anglePoint (w i)=anglePoint (u i) := by
    rcases h i with h|h
    · rw [h]
    · rw [h,anglePoint,anglePoint]; push_cast; rw [add_mul,exp_add,exp_two_pi_mul_I,mul_one]
  have hU (i : Fin n) : transferAt (E,w i)=transferAt (E,u i) := by
    rcases h i with h|h
    · rw [h]
    · rw [h]; unfold transferAt; push_cast; rw [cos_add_two_pi]
  simp only [siteLiftDensity,actualPairs,pairProduct,hz,hU]

theorem site_graph_physical {a b : ℝ} (ha : 0<a) (hb : b<2) :
    ∃ ε>0, ∀ x∈Icc a b, ∀ c∈Icc (-(Real.arccos (x/2))) 0, ∀ v∈Icc 0 ε, ∀ y∈Ioc 0 ε,
      ∀ n A B : ℕ, siteGraphCoefficient n A B x c v ((x:ℂ)+(y:ℂ)*I)=siteCoefficient n A (B:ℤ) ((x:ℂ)+(y:ℂ)*I) := by
  obtain ⟨ε,hε,hM⟩ := compact_mixed_graph (siteGraphFamily_compact a b) (fun _ h => siteGraphFamily_admitted ha hb h)
  refine ⟨ε,hε,?_⟩
  intro x hx c hc v hv y hy n A B
  let E : ℂ := (x:ℂ)+(y:ℂ)*I
  let F := fun q : Fin n → ℂ => siteLiftDensity A B (E,q)
  have hmem (r : ℝ) (hr : r∈angleWindow) : (x,c,r)∈siteGraphFamily a b :=
    ⟨((x,c),r),⟨⟨hx,hc⟩,hr⟩,rfl⟩
  have hout (q z : ℂ) (hq : q∈angleSweep x c v) (hz : z∈angleSweep x c v) :
      (E,q)∈transferDomain ∧ 1-transferAt (E,q)*transferAt (E,z)≠0 := by
    obtain ⟨r,hr,t,ht,rfl⟩ := hq
    obtain ⟨s,hs,w,hw,rfl⟩ := hz
    exact hM _ (hmem r hr) _ (hmem s hs) t ⟨ht.1,ht.2.trans hv.2⟩ w ⟨hw.1,hw.2.trans hv.2⟩ y hy
  have hF : AnalyticOnNhd ℂ F (graphPolycylinder n x c v) := by
    intro q hq
    have hA := siteLiftDensity_analytic A B (p:=(E,q)) (fun i => (hout _ _ (hq i) (hq i)).1) (fun i j => (hout _ _ (hq i) (hq j)).2)
    exact hA.comp₂ analyticAt_const analyticAt_id
  have hSt := product_graph_stokes (ha.trans_le hx.1) (hx.2.trans_lt hb) hv.1 n F hF (siteLiftDensity_periodic A B E)
  have hU (r : ℝ) : transferAt (E,(r:ℂ))=angleRoot E (r:ℂ) := by
    apply sheetRoot_at_upper
    change 0<((x:ℂ)+(y:ℂ)*I-cos (r:ℂ)).im
    simpa [←Complex.ofReal_cos,Complex.mul_im] using hy.1
  unfold siteGraphCoefficient siteCoefficient
  change _*graphCubature x c v F=_
  rw [hSt]; congr 1
  apply setIntegral_congr_fun (cube_compact n).measurableSet
  intro r _
  simp only [F,siteLiftDensity,complexAngles,hU,zpow_natCast,E]
  rfl

end
end LinIsing.ISO
