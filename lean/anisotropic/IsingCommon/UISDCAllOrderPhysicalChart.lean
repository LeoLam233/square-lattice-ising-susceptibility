import IsingCommon.UISDCUnequalChartTransport
import IsingCommon.UISDCLocalCollarTraceApplication

/-! Lines 263–267, 1302–1308, 2787–2792. One conformal radius, one
chart centered at the indicated physical point and one entire open
real arc carry the traces for every derivative simultaneously. -/
namespace LinIsing.UISDC.FixedJets
noncomputable section
open Set Filter Complex Metric ISO Radial.Chart
open scoped Topology BigOperators
set_option maxHeartbeats 1000000

def allOrderArcAt (f : ℂ→ℂ) (D : Set ℂ) (t₀ : ℂ) : Prop :=
  ∃ a>0,∃ ψ : ℂ→ℂ,ψ 0=t₀ ∧
    let U:=ball (0:ℂ) a
    AnalyticOnNhd ℂ ψ U ∧ InjOn ψ U ∧ (∀ z∈U,deriv ψ z≠0) ∧ IsOpen (ψ '' U) ∧
    ψ '' Targets.upperHalf U=D∩ψ '' U ∧ ψ '' Targets.realArc U=frontier D∩ψ '' U ∧
    ∀ j : ℕ,∃ T : ℂ→ℂ,ContinuousOn T (ψ '' Targets.closedHalf U) ∧
      EqOn T (iteratedDeriv j f) (ψ '' Targets.upperHalf U)

theorem all_order_chart_transport {g f coord pref ψ : ℂ→ℂ}
    {D : Set ℂ} {x ρ : ℝ} (hρ : 0<ρ)
    (hjets : ∀ j,∃ T : ℂ→ℂ,ContinuousOn T (ball (x:ℂ) ρ∩{z | 0≤z.im}) ∧
      EqOn T (iteratedDeriv j g) (ball (x:ℂ) ρ∩openUpper))
    (ha : AnalyticAt ℂ ψ 0) (hc : AnalyticAt ℂ coord (ψ 0)) (hp : AnalyticAt ℂ pref (ψ 0))
    (hinv : ∀ᶠ z in 𝓝 (0:ℂ),coord (ψ z)=(x:ℂ)+z)
    (hside : ∀ᶠ z in 𝓝 (0:ℂ),ψ z∈D ↔ 0<z.im)
    (hfun : ∀ᶠ z in 𝓝 (0:ℂ),0<z.im → (f=ᶠ[𝓝 (ψ z)] (fun w => pref w*g (coord w))) ∧ AnalyticAt ℂ g (coord (ψ z))) :
    allOrderArcAt f D (ψ 0) := by
  have hc₀ : coord (ψ 0)=(x:ℂ) := by simpa only [add_zero] using hinv.self_of_nhds
  have H : ∀ᶠ z in 𝓝 (0:ℂ),AnalyticAt ℂ ψ z ∧ AnalyticAt ℂ coord (ψ z) ∧ AnalyticAt ℂ pref (ψ z) ∧
      (ψ z∈D ↔ 0<z.im) ∧ (coord ∘ ψ)=ᶠ[𝓝 z] (fun t => (x:ℂ)+t) ∧
      (0<z.im → (f=ᶠ[𝓝 (ψ z)] (fun w => pref w*g (coord w))) ∧ AnalyticAt ℂ g (coord (ψ z))) := by
    exact ha.eventually_analyticAt.and ((ha.continuousAt.tendsto.eventually hc.eventually_analyticAt).and
      ((ha.continuousAt.tendsto.eventually hp.eventually_analyticAt).and
        (hside.and (hinv.eventually_nhds.and hfun))))
  obtain ⟨R,hR,H⟩:=Metric.eventually_nhds_iff.mp H
  let a:=min R ρ
  let U:=ball (0:ℂ) a
  have ha' : 0<a:=lt_min hR hρ
  have hU : IsOpen U:=isOpen_ball
  have hu {z : ℂ} (hz : z∈U) := H (hz.trans_le (min_le_left _ _))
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
  refine ⟨a,ha',ψ,rfl,hφ,hf,hψ',analytic_chart_image_open hU hφ hψ',?_,?_,?_⟩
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
  · intro j
    choose T hT using hjets
    let C:={z∈U | 0≤z.im}
    let S:=ψ '' C
    let G:=fun w => ∑ i∈Finset.range (j+1),chainCoefficient pref coord j i w*T i (coord w)
    have hmap : MapsTo coord S (ball (x:ℂ) ρ∩{z | 0≤z.im}) := by
      rintro _ ⟨z,⟨hz,hi⟩,rfl⟩
      rw [hright hz]
      refine ⟨?_,by simpa only [mem_ofPred_eq,Complex.add_im,ofReal_im,zero_add] using hi⟩
      simpa only [mem_ball,dist_eq_norm,add_sub_cancel_left,sub_zero] using
        hz.trans_le (min_le_right R ρ)
    have hcoord : ContinuousOn coord S := by
      rintro _ ⟨z,⟨hz,_⟩,rfl⟩
      exact (hu hz).2.1.continuousAt.continuousWithinAt
    refine ⟨G,continuousOn_finsetSum _ (fun i _ => ?_),?_⟩
    · refine (show ContinuousOn (chainCoefficient pref coord j i) S from ?_).mul
        ((hT i).1.comp hcoord hmap)
      rintro _ ⟨z,⟨hz,_⟩,rfl⟩
      exact (chain_coefficient_analytic (hu hz).2.2.1 (hu hz).2.1 j i).continuousAt.continuousWithinAt
    · rintro _ ⟨z,⟨hz,hi⟩,rfl⟩
      have hE : coord (ψ z)∈ball (x:ℂ) ρ∩openUpper :=
        ⟨(hmap ⟨z,⟨hz,hi.le⟩,rfl⟩).1,by rw [hright hz];simpa [openUpper] using hi⟩
      rw [((hu hz).2.2.2.2.2 hi).1.iteratedDeriv_eq j,
        analytic_product_chain_jet pref coord _ j (hu hz).2.2.1 (hu hz).2.1
          ((hu hz).2.2.2.2.2 hi).2]
      exact Finset.sum_congr rfl fun i _ => congrArg (_*·)
        ((hT i).2 hE)


theorem all_order_physical_normalization {D : Set ℂ} {f g h u : ℂ→ℂ} {t₀ : ℂ} {b ρ : ℝ}
    (hinterior : ∀ᶠ t in 𝓝 t₀,t∈D → D∈𝓝 t ∧ AnalyticAt ℂ f t)
    (hh : AnalyticAt ℂ h t₀) (hb : h t₀=(b:ℂ)) (hd : deriv h t₀≠0)
    (hu : AnalyticAt ℂ u t₀) (hn : u t₀≠0)
    (hside : ∀ᶠ t in 𝓝 t₀,t∈D ↔ 0<(h t).im)
    (hobs : ∀ᶠ t in 𝓝 t₀,t∈D → f t=u t*g (h t))
    (hρ : 0<ρ) (hjet : ∀ j,∃ T : ℂ→ℂ,ContinuousOn T (ball (b:ℂ) ρ∩{z | 0≤z.im}) ∧
      EqOn T (iteratedDeriv j g) (ball (b:ℂ) ρ∩ISO.openUpper))
    (weight : ℂ→ℂ) (hweight : AnalyticAt ℂ weight t₀) :
    allOrderArcAt (fun t=>weight t*f t) D t₀ := by
  let H:=hh.hasStrictDerivAt
  let v:=H.localInverse _ _ _ hd
  have hv : AnalyticAt ℂ v (b:ℂ):=hb ▸ hh.analyticAt_localInverse hd
  have hright : ∀ᶠ t in 𝓝 (b:ℂ),h (v t)=t:=hb ▸ H.eventually_right_inverse hd
  have hvb : v b=t₀:=by simpa only [hb] using (H.eventually_left_inverse hd).self_of_nhds
  let addB:=fun z : ℂ=>(b:ℂ)+z
  let ψ:=v∘addB
  have hB : AnalyticAt ℂ addB 0:=analyticAt_const.add analyticAt_id
  have hB₀ : addB 0=(b:ℂ):=add_zero _
  have hψ : AnalyticAt ℂ ψ 0:=hv.comp_of_eq hB hB₀
  have hψ₀ : ψ 0=t₀:=by simp [ψ,addB,hvb]
  have hψt : Tendsto ψ (𝓝 0) (𝓝 t₀):=hψ₀ ▸ hψ.continuousAt.tendsto
  have htB : Tendsto addB (𝓝 0) (𝓝 (b:ℂ)):=hB₀ ▸ hB.continuousAt.tendsto
  have hinv : ∀ᶠ z in 𝓝 (0:ℂ),h (ψ z)=(b:ℂ)+z:=htB.eventually hright
  have hs : ∀ᶠ z in 𝓝 (0:ℂ),ψ z∈D ↔ 0<z.im := by
    filter_upwards [hψt.eventually hside,hinv] with z he hi
    simpa only [hi,add_im,ofReal_im,zero_add] using he
  have hu' : ∀ᶠ t in 𝓝 t₀,u t≠0:=hu.continuousAt.eventually_ne hn
  have hd' : ∀ᶠ t in 𝓝 t₀,deriv h t≠0:=hh.deriv.continuousAt.eventually_ne hd
  rw [←hψ₀]
  refine all_order_chart_transport (g:=g) (coord:=h) (pref:=fun w=>weight w*u w) (ψ:=ψ)
    hρ hjet hψ (hψ₀.symm ▸ hh) (hψ₀.symm ▸ hweight.mul hu) hinv hs ?_
  filter_upwards [hs,hψt.eventually hobs.eventually_nhds,hψt.eventually hu'.eventually_nhds,
    hψt.eventually hh.eventually_analyticAt,hψt.eventually hu.eventually_analyticAt,
    hψt.eventually hd',hψt.eventually hinterior] with z hz he hn' hh' hu'' hd'' hI hi
  have hD' := hz.mpr hi
  have hEq : f=ᶠ[𝓝 (ψ z)] (fun w=>u w*g (h w)) :=
    (he.and (hI hD').1).mono fun _ hp=>hp.1 hp.2
  constructor
  · exact hEq.mono (fun w hw=>(congrArg (weight w*·) hw).trans (mul_assoc _ _ _).symm)
  · apply Negative.Transport.analytic_target_of_local_coordinate hh' hd''
      ((hI hD').2.div hu'' hn'.self_of_nhds)
    exact (hEq.and hn').mono (fun w hw=>by change f w/u w=g (h w);rw [hw.1];field_simp [hw.2])


end
end LinIsing.UISDC.FixedJets
