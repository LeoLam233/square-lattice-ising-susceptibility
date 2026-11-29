import IsingCommon.ISOUpperChartGraph

/-! The numerator of the true angular pullback at every collision has
one common nonzero complex phase. The chart whose center is computed
occurs on the same fixed upper half-disk representative of the physical
Haar integral, for each signed particle number. -/
namespace LinIsing.ISO
noncomputable section
open Set Filter Complex Metric MeasureTheory
open scoped Topology BigOperators

theorem physical_center_phase {m : ℕ} {σ : Sign} {x q : ℝ} (hx : 0<x) (h₂ : x<2)
    (hc : isCollision σ x (m+1) q) (v : ℝ) :
    let L := 1+(v:ℂ)*I
    (∀ᶠ w : ℂ × (Fin m → ℝ) in 𝓝 0,
      haarFactor (m+1)*spatialVolume (sectionBulk σ ((x:ℂ)+w.1)) (profileHomotopy σ (periodicContourProfile x)) v (centerVector m q+w.2)=
        (planeVandermonde (realTangentMap w.2):ℂ)*chartB σ x q L (w.1,complexTangent (independentAngles w.2))/chartD σ x q L (w.1,complexTangent (independentAngles w.2))) ∧
      0<centerWeight (m+1) (boundaryPhase x q) ∧ commonCenterPhase (m+1) L≠0 ∧
      chartB (n:=m+1) σ x q L 0=(centerWeight (m+1) (boundaryPhase x q):ℂ)*commonCenterPhase (m+1) L := by
  let L := 1+(v:ℂ)*I
  have hn : L≠0 := by intro h; have he := congrArg Complex.re h; simp [L,Complex.mul_re] at he
  obtain ⟨hp,he⟩ := every_collision_center hx h₂ hc L
  refine ⟨physical_chart_density_germ hx h₂ hc v,hp,commonCenterPhase_ne_zero hn,?_⟩
  have hz : chartRoots (n:=m+1) x q L 0=fun _ => upperRoot ((x:ℂ)-Complex.cos (q:ℂ)) := by
    funext i; simp [chartRoots]
  change chartNumerator σ (q:ℂ) L 0 (chartRoots x q L 0)=_
  rw [hz]
  exact he

end
end LinIsing.ISO
