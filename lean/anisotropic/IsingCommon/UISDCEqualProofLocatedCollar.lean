import IsingCommon.UISDCEqualProofPhysicalCollars
import IsingCommon.UISDCBoundaryTargets
/-! UISDC 2796–2815. Retain the prescribed energy chart and shrink
its entire disk into a prescribed open neighborhood, for the
continued physical energy unit in the original scalar variable. -/
namespace LinIsing.UISDC.Radial.Chart
noncomputable section
open Set Filter Complex Metric ISO
open scoped Topology BigOperators
set_option maxHeartbeats 1100000

theorem energy_chart_transport_into {W : Set ℂ} (hW : IsOpen W) {p : ISO.Phase} {σ : ISO.Sign} {f coord pref ψ : ℂ→ℂ}
    {D : Set ℂ} {x ρ : ℝ} (hρ : 0<ρ) {r : ℕ}
    (hjets : ∀ j≤r,∃ T : ℂ→ℂ,ContinuousOn T (ball (x:ℂ) ρ∩{z | 0≤z.im}) ∧
      EqOn T (iteratedDeriv j (fullEnergy p σ)) (ball (x:ℂ) ρ∩openUpper))
    (ha : AnalyticAt ℂ ψ 0) (hc : AnalyticAt ℂ coord (ψ 0)) (hp : AnalyticAt ℂ pref (ψ 0))
    (hinv : ∀ᶠ z in 𝓝 (0:ℂ),coord (ψ z)=(x:ℂ)+z)
    (hside : ∀ᶠ z in 𝓝 (0:ℂ),ψ z∈D ↔ 0<z.im)
    (hfun : ∀ᶠ z in 𝓝 (0:ℂ),0<z.im → f=ᶠ[𝓝 (ψ z)] (fun w => pref w*fullEnergy p σ (coord w))) :
    ψ 0∈W → ∃ a>0,let U:=ball (0:ℂ) a
      MapsTo ψ U W ∧ AnalyticOnNhd ℂ ψ U ∧ InjOn ψ U ∧ (∀ z∈U,deriv ψ z≠0) ∧ IsOpen (ψ '' U) ∧
      ψ '' Targets.upperHalf U=D∩ψ '' U ∧ ψ '' Targets.realArc U=frontier D∩ψ '' U ∧
      ∀ j≤r,∃ T : ℂ→ℂ,ContinuousOn T (ψ '' Targets.closedHalf U) ∧ EqOn T (iteratedDeriv j f) (ψ '' Targets.upperHalf U) := by
  intro h₀
  obtain ⟨η,hη,hηW⟩:=Metric.mem_nhds_iff.mp (ha.continuousAt.preimage_mem_nhds (hW.mem_nhds h₀))
  have hc₀ : coord (ψ 0)=(x:ℂ) := by simpa only [add_zero] using hinv.self_of_nhds
  have H : ∀ᶠ z in 𝓝 (0:ℂ),AnalyticAt ℂ ψ z ∧ AnalyticAt ℂ coord (ψ z) ∧ AnalyticAt ℂ pref (ψ z) ∧
      (ψ z∈D ↔ 0<z.im) ∧ (coord ∘ ψ)=ᶠ[𝓝 z] (fun t => (x:ℂ)+t) ∧
      (0<z.im → f=ᶠ[𝓝 (ψ z)] (fun w => pref w*fullEnergy p σ (coord w))) := by
    exact ha.eventually_analyticAt.and ((ha.continuousAt.tendsto.eventually hc.eventually_analyticAt).and
      ((ha.continuousAt.tendsto.eventually hp.eventually_analyticAt).and
        (hside.and (hinv.eventually_nhds.and hfun))))
  obtain ⟨R,hR,H⟩:=Metric.eventually_nhds_iff.mp H
  let a:=min (min R ρ) η
  let U:=ball (0:ℂ) a
  have ha' : 0<a:=lt_min (lt_min hR hρ) hη
  have hU : IsOpen U:=isOpen_ball
  have hu {z : ℂ} (hz : z∈U) := H ((hz.trans_le (min_le_left _ _)).trans_le (min_le_left _ _))
  have hφ : AnalyticOnNhd ℂ ψ U:=fun _ hz => (hu hz).1
  have hψ' (z : ℂ) (hz : z∈U) : deriv ψ z≠0 := by
    have hd:=((hu hz).2.1.differentiableAt.hasDerivAt.comp z (hφ z hz).differentiableAt.hasDerivAt).deriv
    have he:=(hu hz).2.2.2.2.1.deriv_eq
    have hid : HasDerivAt (fun t : ℂ => (x:ℂ)+t) 1 z:=(hasDerivAt_id z).const_add _
    intro hn
    rw [he,hid.deriv,hn,mul_zero] at hd
    exact one_ne_zero hd
  have hright {z : ℂ} (hz : z∈U) : coord (ψ z)=(x:ℂ)+z:=(hu hz).2.2.2.2.1.self_of_nhds
  have hf : Set.InjOn ψ U := fun v hv w hw h =>
    add_left_cancel ((hright hv).symm.trans ((congrArg coord h).trans (hright hw)))
  have hfront {z : ℂ} (hz : z∈U) : ψ z∈frontier D ↔ z.im=0 :=
    frontier_in_coordinate ((hφ z hz).hasStrictDerivAt.map_nhds_eq (hψ' z hz))
      (Filter.eventually_of_mem (hU.mem_nhds hz) (fun _ hw => (hu hw).2.2.2.1))
  refine ⟨a,ha',fun _ hz => hηW (ball_subset_ball (min_le_right _ _) hz),hφ,hf,hψ',analytic_chart_image_open hU hφ hψ',?_,?_,?_⟩
  · ext w
    constructor
    · rintro ⟨z,⟨hz,hi⟩,rfl⟩
      exact ⟨(hu hz).2.2.2.1.mpr hi,⟨z,hz,rfl⟩⟩
    · rintro ⟨hd,z,hz,rfl⟩
      exact ⟨z,⟨hz,(hu hz).2.2.2.1.mp hd⟩,rfl⟩
  · ext w
    constructor
    · rintro ⟨z,⟨hz,hi⟩,rfl⟩
      exact ⟨(hfront hz).mpr hi,⟨z,hz,rfl⟩⟩
    · rintro ⟨hd,z,hz,rfl⟩
      exact ⟨z,⟨hz,(hfront hz).mp hd⟩,rfl⟩
  · intro j hj
    have hS (i : ℕ) : ∃ T : ℂ→ℂ,i≤r → ContinuousOn T (ball (x:ℂ) ρ∩{z | 0≤z.im}) ∧
        EqOn T (iteratedDeriv i (fullEnergy p σ)) (ball (x:ℂ) ρ∩openUpper) := by
      by_cases hi : i≤r
      · obtain ⟨T,ht⟩:=hjets i hi
        exact ⟨T,fun _ => ht⟩
      · exact ⟨0,fun hh => (hi hh).elim⟩
    choose T hT using hS
    let C:={z∈U | 0≤z.im}
    let S:=ψ '' C
    let G:=fun w => ∑ i∈Finset.range (j+1),chainCoefficient pref coord j i w*T i (coord w)
    have hmap : MapsTo coord S (ball (x:ℂ) ρ∩{z | 0≤z.im}) := by
      rintro _ ⟨z,⟨hz,hi⟩,rfl⟩
      rw [hright hz]
      refine ⟨?_,by simpa only [mem_ofPred_eq,Complex.add_im,ofReal_im,zero_add] using hi⟩
      simpa only [mem_ball,dist_eq_norm,add_sub_cancel_left,sub_zero] using
        (hz.trans_le (min_le_left _ _)).trans_le (min_le_right R ρ)
    have hcoord : ContinuousOn coord S := by
      rintro _ ⟨z,⟨hz,_⟩,rfl⟩
      exact (hu hz).2.1.continuousAt.continuousWithinAt
    refine ⟨G,continuousOn_finsetSum _ (fun i hi => ?_),?_⟩
    · refine (show ContinuousOn (chainCoefficient pref coord j i) S from ?_).mul
        ((hT i ((Nat.le_of_lt_succ (Finset.mem_range.mp hi)).trans hj)).1.comp hcoord hmap)
      rintro _ ⟨z,⟨hz,_⟩,rfl⟩
      exact (chain_coefficient_analytic (hu hz).2.2.1 (hu hz).2.1 j i).continuousAt.continuousWithinAt
    · rintro _ ⟨z,⟨hz,hi⟩,rfl⟩
      have hE : coord (ψ z)∈ball (x:ℂ) ρ∩openUpper :=
        ⟨(hmap ⟨z,⟨hz,hi.le⟩,rfl⟩).1,by rw [hright hz];simpa [openUpper] using hi⟩
      rw [((hu hz).2.2.2.2.2 hi).iteratedDeriv_eq j,
        analytic_product_chain_jet pref coord _ j (hu hz).2.2.1 (hu hz).2.1
          (fullEnergy_analytic p σ _ (Or.inl (show 0<(coord (ψ z)).im from hE.2).ne'))]
      exact Finset.sum_congr rfl fun i hi => congrArg (_*·)
        ((hT i ((Nat.le_of_lt_succ (Finset.mem_range.mp hi)).trans hj)).2 hE)

end
end LinIsing.UISDC.Radial.Chart
