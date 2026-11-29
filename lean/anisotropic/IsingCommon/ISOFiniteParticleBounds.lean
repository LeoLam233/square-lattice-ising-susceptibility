import IsingCommon.ISOFiniteJetGerm

/-! The complete finite particle at a smaller nonresonant order,
or below its own radial divergence threshold, has bounded derivatives.
At a critical order all complete cutoff integrals are added on the same
ray with the same rotation. The complementary graph stays bounded. -/
namespace LinIsing.ISO
noncomputable section
open Set Filter Complex Metric MeasureTheory
open scoped Topology BigOperators

theorem finite_sum_norm_bounded {ι : Type*} (S : Finset ι) {g : ι → ℝ → ℂ}
    (h : ∀ i∈S,∃ C : ℝ,∀ᶠ (t : ℝ) in 𝓝[>] (0:ℝ),‖g i t‖≤C) :
    ∃ C : ℝ,∀ᶠ (t : ℝ) in 𝓝[>] (0:ℝ),‖∑ i∈S,g i t‖≤C := by
  classical
  have h' (i : ι) : ∃ C : ℝ, i∈S → ∀ᶠ (t : ℝ) in 𝓝[>] (0:ℝ),‖g i t‖≤C := by
    by_cases hi : i∈S
    · obtain ⟨c,hc⟩ := h i hi; exact ⟨c,fun _ => hc⟩
    · exact ⟨0,fun hmem => (hi hmem).elim⟩
  choose C hC using h'
  refine ⟨∑ i∈S,C i,?_⟩
  filter_upwards [(Filter.eventually_all_finset S).mpr hC] with t ht
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum ht)

theorem complete_subcritical_chart_bound {m j : ℕ} (hm : 0<m) {σ : Sign} {x q ε : ℝ}
    (hx : 0<x) (h₂ : x<2) (hc : isCollision σ x (m+1) q) (he : 0<ε) (hsub : -1<radialExponent (m+1) (j+1)) :
    let L := 1+(ε:ℂ)*I
    ∀ᶠ (R : ℝ) in 𝓝[>] (0:ℝ),∃ C : ℝ,∀ᶠ (t : ℝ) in 𝓝[>] (0:ℝ),‖iteratedDeriv j (localChartIntegral m σ x q L R) (L^2*(t:ℂ))‖≤C := by
  let L : ℂ := 1+(ε:ℂ)*I
  let η := fun t : ℝ => L^2*(t:ℂ)
  have hη : Tendsto η (𝓝[>] 0) (𝓝[openUpper] 0) := tilted_offset_germ he
  have hg := actual_full_jet_uniform hm hx h₂ hc he hsub
  filter_upwards [physical_local_chart_jets hx h₂ hc he,uniform_cutoff_integral_bound hm hg] with R hi hb
  obtain ⟨r,hr,hi⟩ := hi
  obtain ⟨ρ,hρ,M,hM⟩ := hb
  have hv := hη.eventually (self_mem_nhdsWithin : openUpper∈𝓝[openUpper] (0:ℂ))
  have hn : ∀ᶠ (t : ℝ) in 𝓝[>] (0:ℝ),‖η t‖<min r ρ := by
    simpa only [mem_ball,dist_zero_right] using (hη.mono_right nhdsWithin_le_nhds).eventually (ball_mem_nhds 0 (lt_min hr hρ))
  refine ⟨M,?_⟩
  filter_upwards [hv,hn] with t h₁ h₂'
  rw [hi (η t) (h₂'.trans_le (min_le_left _ _)) h₁ j]
  exact hM (η t) (le_of_lt h₁) (h₂'.trans_le (min_le_right _ _))

theorem complete_subcritical_particle_bound {m j : ℕ} (hm : 0<m) (σ : Sign) {x : ℝ} (hx : 0<x) (h₂ : x<2)
    (hno : ∀ θ,onGrid σ (m+1) θ → x≠1+Real.cos θ)
    (hsub : ∀ q,isCollision σ x (m+1) q → -1<radialExponent (m+1) (j+1)) :
    ∀ᶠ (ε : ℝ) in 𝓝[>] (0:ℝ),boundedOnRay (iteratedDeriv j (particleCoefficient σ (m+1))) x ε := by
  filter_upwards [finite_particle_ray_formula hm σ hx h₂ hno,self_mem_nhdsWithin] with ε hε hep
  have he : 0<ε := hep
  let L : ℂ := 1+(ε:ℂ)*I
  let S := collisionCenters σ x m
  have hc (q : ℝ) (hq : q∈S) := complete_subcritical_chart_bound hm hx h₂ (collisionCenters_mem.mp hq) he (hsub q (collisionCenters_mem.mp hq))
  obtain ⟨R,⟨hreg,hid⟩,hC⟩ := (hε.and ((Filter.eventually_all_finset S).mpr hc)).exists
  obtain ⟨B,hB⟩ := hreg j
  let f := fun q (t : ℝ) => iteratedDeriv j (localChartIntegral m σ x q L R) (L^2*(t:ℂ))
  obtain ⟨A,hA⟩ := finite_sum_norm_bounded S (g:=f) hC
  refine ⟨B+A,?_⟩
  filter_upwards [hid,hB,hA] with t ht h₁ h₂'
  rw [ht j]
  exact (norm_add_le _ _).trans (add_le_add h₁ h₂')

theorem complete_critical_particle_divergence {m : ℕ} (hm : 0<m) (σ : Sign) {x : ℝ} (hx : 0<x) (h₂ : x<2)
    (hno : ∀ θ,onGrid σ (m+1) θ → x≠1+Real.cos θ) (hex : ∃ q,isCollision σ x (m+1) q) :
    let k := criticalOrder (m+1)
    ∀ᶠ (ε : ℝ) in 𝓝[>] (0:ℝ), Tendsto (fun t : ℝ => (phaseRotation (derivativePhase (m+1) k (1+(ε:ℂ)*I))*
      iteratedDeriv k (particleCoefficient σ (m+1)) (ray x ε t)).re) (𝓝[>] 0) atTop := by
  filter_upwards [finite_particle_ray_formula hm σ hx h₂ hno,self_mem_nhdsWithin] with ε hε hep
  have he : 0<ε := hep
  let L : ℂ := 1+(ε:ℂ)*I
  let k := criticalOrder (m+1)
  let ω := phaseRotation (derivativePhase (m+1) k L)
  let S := collisionCenters σ x m
  have hc (q : ℝ) (hq : q∈S) := complete_critical_chart_divergence hm hx h₂ (collisionCenters_mem.mp hq) he
  obtain ⟨R,⟨hreg,hid⟩,hC⟩ := (hε.and ((Filter.eventually_all_finset S).mpr hc)).exists
  obtain ⟨B,hB⟩ := hreg k
  let f := fun q (t : ℝ) => (ω*iteratedDeriv k (localChartIntegral m σ x q L R) (L^2*(t:ℂ))).re
  obtain ⟨q,hq⟩ := hex
  have hsum := nonempty_finite_sum_diverges (s:=S) (f:=f) ⟨q,collisionCenters_mem.mpr hq⟩ hC
  apply tendsto_atTop_mono' _ _ (tendsto_atTop_add_const_right _ (-(‖ω‖*B)) hsum)
  filter_upwards [hid,hB] with t ht hb
  rw [ht k,mul_add,Complex.add_re,Finset.mul_sum,Complex.re_sum]
  have hu : |(ω*iteratedDeriv k (regularParticleRemainder m σ x ε R) (ray x ε t)).re|≤‖ω‖*B := (Complex.abs_re_le_norm _).trans
    (by rw [norm_mul]; exact mul_le_mul_of_nonneg_left hb (norm_nonneg _))
  have hh := (abs_le.mp hu).1
  change (∑ q∈S,f q t)+(-(‖ω‖*B))≤(ω*iteratedDeriv k (regularParticleRemainder m σ x ε R) (ray x ε t)).re+∑ q∈S,f q t
  linarith

end
end LinIsing.ISO
