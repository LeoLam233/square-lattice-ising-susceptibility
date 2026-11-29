import IsingCommon.ISOCollisionCutoff
import IsingCommon.ISOLocalDomination

/-! Add back the entire complement of the critical annulus *within*
each smooth collision cutoff. In the original common rotation every
such point has nonnegative top-pole density. The complete cutoff
integral is therefore at least the divergent inner annulus. -/
namespace LinIsing.ISO
noncomputable section
open Set Filter Complex Metric MeasureTheory
open scoped Topology BigOperators

def chartWindow (m : ℕ) (R : ℝ) : Set (Fin m → ℝ) := (realTangentEquiv m) ⁻¹' closedBall 0 R

theorem chartWindow_compact (m : ℕ) (R : ℝ) : IsCompact (chartWindow m R) :=
  (realTangentEquiv m).toHomeomorph.isClosedEmbedding.isCompact_preimage (isCompact_closedBall _ _)

theorem chartWindow_mem {m : ℕ} {y : Fin m → ℝ} {R : ℝ} :
    y∈chartWindow m R ↔ ‖realTangentMap y‖≤R := by
  change dist (realTangentMap y) 0≤R ↔ _; rw [dist_zero_right]

theorem chartRadius_zero {m : ℕ} (y : Fin m → ℝ) : chartRadius 0 y=‖realTangentMap y‖ := by
  simp only [chartRadius,show centerVector m 0=0 from rfl,sub_zero]

def rotatedTopCutoff (m : ℕ) (σ : Sign) (x q : ℝ) (L : ℂ) (k : ℕ) (R t : ℝ) : ℝ :=
  ∫ y in chartWindow m R,collisionCutoff 0 R y*planeVandermonde (realTangentMap y)*localPoleScalar σ x q L k t y

theorem physical_complete_top_cutoff {m : ℕ} (hm : 0<m) {σ : Sign} {x q : ℝ} {L : ℂ} (hL : L≠0)
    (hx : 0<x) (h₂ : x<2) (hc : isCollision σ x (m+1) q) :
    ∀ᶠ R in 𝓝[>] (0:ℝ),Tendsto (rotatedTopCutoff m σ x q L (criticalOrder (m+1)) R) (𝓝[>] 0) atTop := by
  let n := m+1
  let k := criticalOrder n
  let B := chartB (n:=n) σ x q L
  let D := chartD (n:=n) σ x q L
  obtain ⟨c,hc',hbound⟩ := rotated_top_pole_lower hL (Nat.succ_pos m) hx h₂ hc k
  have hne : ∀ᶠ w in rayFilter n,D (rayChart L w)≠0 := by
    have h := (ray_denominator_ratio hL (Nat.succ_pos m) hx h₂ hc).eventually_ne (by norm_num : (1:ℂ)≠0)
    filter_upwards [h] with w hw he; exact hw (by change D (rayChart L w)/_=0; rw [he,zero_div])
  have hU : Tendsto (rayChart (n:=n) L) (rayFilter n) (𝓝 0) := (rayChart_tendsto L).mono_left nhdsWithin_le_nhds
  have hb := hU.eventually (chartB_analytic (n:=n) σ L hx h₂ hc.1).eventually_analyticAt
  have hd := hU.eventually (chartD_analytic (n:=n) σ L hx h₂ hc.1).eventually_analyticAt
  obtain ⟨ρ,hρ,hsmall⟩ := Metric.mem_nhdsWithin_iff.mp (hbound.and (hne.and (hb.and hd)))
  obtain ⟨δ,hδ,hann⟩ := physical_top_annulus_diverges hm hL hx h₂ hc
  have hsm : ∀ᶠ R in 𝓝[>] (0:ℝ), R<min ρ δ := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (lt_min hρ hδ))
  filter_upwards [hsm,self_mem_nhdsWithin] with R hR hp
  have hRp : 0<R := hp
  have hRρ := hR.trans_le (min_le_left _ _)
  have hRδ := hR.trans_le (min_le_right _ _)
  apply tendsto_atTop_mono' _ _ (hann (R/2) (half_pos hRp) (by linarith))
  have htρ : ∀ᶠ t in 𝓝[>] (0:ℝ),t<ρ := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hρ)
  filter_upwards [htρ,self_mem_nhdsWithin] with t ht htp
  have ht' : 0<t := htp
  let S := independentAnnulus m (Real.sqrt t) (R/2)
  let K := chartWindow m R
  let f := fun y : Fin m → ℝ => collisionCutoff 0 R y*planeVandermonde (realTangentMap y)*localPoleScalar σ x q L k t y
  let Y := fun y : Fin m → ℝ => rayChart L (t,independentAngles y)
  have hY : Continuous Y := by
    have hQ : Continuous (rayChart (n:=n) L) := by unfold rayChart complexTangent; fun_prop
    exact hQ.comp (continuous_const.prodMk (independentAngles_continuous m))
  have hw (y : Fin m → ℝ) (hy : y∈K) : (t,independentAngles y)∈ball 0 ρ ∩ rayDomain n := by
    refine ⟨?_,ht',independentAngles_sum y⟩
    rw [mem_ball,dist_zero_right]
    change max ‖t‖ ‖independentAngles y‖<ρ
    exact max_lt (by simpa only [Real.norm_eq_abs,abs_of_pos ht'] using ht)
      (((independentAngles_norm_le y).trans (chartWindow_mem.mp hy)).trans_lt hRρ)
  have hf : IntegrableOn f K volume := by
    apply ContinuousOn.integrableOn_compact (chartWindow_compact m R)
    intro y hy
    obtain ⟨_,h₀,hB,hD⟩ := hsmall (hw y hy)
    have htop := (topPoleTerm_continuousAt hB hD h₀ k).comp (f:=Y) hY.continuousAt
    exact ((((collisionCutoff_smooth (d:=1) (m:=m) 0 R).continuous.continuousAt.mul (independentVandermonde_continuous m).continuousAt).mul
      (Complex.continuous_re.continuousAt.comp (continuousAt_const.mul htop)))).continuousWithinAt
  have hnon : 0≤ᵐ[volume.restrict K] f := by
    filter_upwards [ae_restrict_mem (μ:=volume) (chartWindow_compact m R).measurableSet] with y hy
    have h := (hsmall (hw y hy)).1
    change c/(t+tangentQ (independentAngles y))^(k+1)≤localPoleScalar σ x q L k t y at h
    rw [independentAngles_quadratic] at h
    exact mul_nonneg (mul_nonneg (collisionCutoff_range 0 R y).1 (planeVandermonde_nonneg _)) ((by positivity : 0≤c/(t+‖realTangentMap y‖^2)^(k+1)).trans h)
  have heq : physicalTopAnnulus m σ x q L k (R/2) t=∫ y in S,f y := by
    apply setIntegral_congr_fun (independentAnnulus_measurable _ _ _)
    intro y hy
    have hr : chartRadius 0 y≤R/2 := by rw [chartRadius_zero]; exact hy.2
    simp only [f,collisionCutoff_inside hRp hr,one_mul]
  rw [heq]
  exact setIntegral_mono_set hf hnon (Eventually.of_forall (fun y (hy : y∈S) => chartWindow_mem.mpr (hy.2.trans (by linarith))))

end
end LinIsing.ISO
