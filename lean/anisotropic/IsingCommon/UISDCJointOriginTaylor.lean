import IsingCommon.UISDCEqualHolomorphicSeries
import IsingCommon.UISDCLocalTransferSeries
import IsingCommon.UISDCDecoupledAxis

/-! At the HT origin the Taylor expansion uses the actual two-coupling
lattice particles. On a fixed disk each derivative has an absolutely
summable bound, including the coefficient at the origin. -/
namespace LinIsing.UISDC.EqualRatio
noncomputable section
open Set Filter Metric Complex Targets Lines BoundaryJets.Tails
open scoped Topology BigOperators

theorem origin_particle_taylor :
    ∃ r>(0:ℝ),∀ j : ℕ,∃ B : ℕ→ℝ,Summable B ∧
      (∀ k,∀ s∈closedBall (0:ℂ) r,‖iteratedDeriv j (descendedParticle .high k) s‖≤B k) ∧
      ∀ s∈ball (0:ℂ) r,HasSum (fun k=>iteratedDeriv j (descendedParticle .high k) s / (j.factorial:ℂ))
        (iteratedDeriv j (isoReduced .high) s / (j.factorial:ℂ)) := by
  obtain ⟨g,hg,hm,_,hR⟩:=high_biholomorphism.2.2
  let V:=fun s : ℂ=>slice 1 (g s)
  have hd : closedBall (0:ℂ) (1/2)⊆disk := by
    intro s hs
    have hh:=mem_closedBall.mp hs
    rw [dist_zero_right] at hh
    change ‖s‖<1
    linarith
  have hV {s : ℂ} (hs : s∈disk) : AnalyticAt ℂ V s := (slice_analytic 1 (g s)).comp (hg s hs)
  have hD {s : ℂ} (hs : s∈disk) : V s∈phaseDomain .high := by
    have hh : g s∈sliceRegion .high 1:=hm hs
    rwa [←(slice_interior one_pos .high).1] at hh
  obtain ⟨M,hM,_,hb⟩:=InteriorSite.compact_global_particle .high
    ((isCompact_closedBall (0:ℂ) (1/2)).image_of_continuousOn
      (fun _ hs=>(hV (hd hs)).continuousAt.continuousWithinAt))
    (image_subset_iff.mpr (fun _ hs=>hD (hd hs)))
  have deq (k : ℕ) {s : ℂ} (hs : s∈disk) :
      descendedParticle .high k s=globalParticle .high k (V s) := by
    simpa only [hR hs] using particle_sinh .high k (g s)
  have hopen : IsOpen disk := isOpen_lt continuous_norm continuous_const
  have ha (k : ℕ) : AnalyticOnNhd ℂ (descendedParticle .high k) (closedBall (0:ℂ) (1/2)) := by
    intro s hs
    have happ : AnalyticAt ℂ (fun u=>globalParticle .high k (V u)) s := by
      apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
      filter_upwards [hopen.mem_nhds (hd hs)] with u hu
      exact (InteriorSite.global_particle_differentiable .high k (hD hu)).comp u (hV hu).differentiableAt
    apply happ.congr
    filter_upwards [hopen.mem_nhds (hd hs)] with u hu using (deq k hu).symm
  have bound (k : ℕ) (u : ℂ) (hu : u∈closedBall (0:ℂ) (1/2)) : ‖descendedParticle .high k u‖≤M k := by
    rw [deq k (hd hu)]
    exact hb k _ (mem_image_of_mem _ hu)
  let b : ℝ:=1/2
  have hpos : 0<b:=by norm_num [b]
  refine ⟨b/2,half_pos hpos,?_⟩
  intro j
  let B:=fun k : ℕ=>(j.factorial:ℝ)*M k/(b/2)^j
  have hB : Summable B := by
    convert hM.mul_left ((j.factorial:ℝ)/(b/2)^j) using 1
    funext k
    dsimp [B]
    ring
  have hbound (k : ℕ) (s : ℂ) (hs : s∈closedBall (0:ℂ) (b/2)) := uniform_disk_jet_bound hpos (ha k) (bound k) hs j
  refine ⟨B,hB,hbound,?_⟩
  intro s hs
  have hs' := hd ((closedBall_subset_closedBall (half_le_self hpos.le)) (ball_subset_closedBall hs))
  have hsum : Summable (fun k=>iteratedDeriv j (descendedParticle .high k) s) :=
    Summable.of_norm_bounded hB (fun k=>hbound k s (ball_subset_closedBall hs))
  have eqj:=uniform_disk_iteratedDeriv_tsum hpos hM ha bound hs j
  have near : (fun u=>∑' k,descendedParticle .high k u) =ᶠ[𝓝 s] isoReduced .high := by
    filter_upwards [hopen.mem_nhds hs'] with u hu
    exact (physical_scalar_analytic_identity .high hu).trans (normalized_angular_identity .high hu).symm
  rw [near.iteratedDeriv_eq j] at eqj
  rw [eqj]
  exact hsum.hasSum.div_const _

end
end LinIsing.UISDC.EqualRatio
