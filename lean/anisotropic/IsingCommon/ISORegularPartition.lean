import IsingCommon.ISOCollisionCutoff

/-! Choose the finite cutoff family from all and only the actual collision
angles. The residual part, expressed on the original integration cube,
vanishes on their inner neighborhoods and extends through the energy x. -/
namespace LinIsing.ISO
noncomputable section
open Set Filter Complex Metric MeasureTheory
open scoped Topology BigOperators

def collisionCenters (σ : Sign) (x : ℝ) (m : ℕ) : Finset ℝ := (finite_collision_angles σ x (Nat.succ_pos m)).toFinset

theorem collisionCenters_mem {σ : Sign} {x q : ℝ} {m : ℕ} :
    q∈collisionCenters σ x m ↔ isCollision σ x (m+1) q := Set.Finite.mem_toFinset _

theorem regular_partition_on_cube {m : ℕ} (hm : 0<m) (σ : Sign) (x v : ℝ) {S : Finset ℝ} {R : ℝ}
    (hR : 0<R) (hs : ∀ q∈S,∀ p∈S,q≠p → 2*R < |q-p|) :
    regularGraphIntegral σ x v (angularCube m) (regularCutoff S R)=
      regularGraphIntegral σ x v (regularChartRegion m S R) (regularCutoff S R) := by
  funext E
  unfold regularGraphIntegral
  congr 1
  apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (cube_compact m).measurableSet (fun _ h => h.1)
  intro a ha
  have he := (regularCutoff_properties hm hR hs a).2 ha.1 ha.2
  simp only [he,ofReal_zero,zero_mul]

theorem physical_cutoff_complement {m : ℕ} (hm : 0<m) (σ : Sign) {x : ℝ} (hx : 0<x) (h₂ : x<2)
    (hno : ∀ θ,onGrid σ (m+1) θ → x≠1+Real.cos θ) :
    ∃ s>0,∀ v∈Ioc 0 s,∀ᶠ R in 𝓝[>] (0:ℝ),∃ ρ>0,
      AnalyticOnNhd ℂ (regularGraphIntegral (m:=m) σ x v (angularCube m) (regularCutoff (collisionCenters σ x m) R)) (ball (x:ℂ) ρ) := by
  obtain ⟨s,hs,hreg⟩ := physical_regular_graph_integral hm σ hx h₂ hno
  refine ⟨s,hs,?_⟩
  intro v hv
  let S := collisionCenters σ x m
  filter_upwards [eventual_chart_separation S,self_mem_nhdsWithin] with R hsep hR
  have hp : 0<R := hR
  let K := regularChartRegion m S R
  have he (a : Fin m → ℝ) (ha : a∈K) (q : ℝ) (hq : isCollision σ x (m+1) q) : a≠fun _ => q := by
    intro h
    have hh : q∈S := collisionCenters_mem.mpr hq
    exact regularChartRegion_excludes hp hh (h ▸ ha)
  obtain ⟨ρ,hρ,hA⟩ := hreg v hv K (regularChartRegion_compact _ _ _) (fun _ hh => hh.1) he
  refine ⟨ρ,hρ,?_⟩
  rw [regular_partition_on_cube hm σ x v hp hsep]
  exact hA (regularCutoff S R) (regularCutoff_smooth (d:=1) m S R).continuous.measurable (fun a _ => (regularCutoff_properties hm hp hsep a).1)

end
end LinIsing.ISO
