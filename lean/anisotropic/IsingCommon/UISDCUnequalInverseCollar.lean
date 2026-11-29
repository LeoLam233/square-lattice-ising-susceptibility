import IsingCommon.UISDCUnequalChartTransport
import IsingCommon.UISDCLocalCollarTraceApplication

/-! Lines 1302–1308, 2796–2801. An actual physical normalization
identifies the analytic upper energy function in the inverse chart.
Transport the whole finite family of jets for each analytic multiplier. -/
namespace LinIsing.UISDC.FixedJets
noncomputable section
open Set Filter Metric Complex
open scoped Topology

theorem arc_from_physical_normalization {D : Set ℂ} (hD : IsOpen D)
    {f g h u : ℂ→ℂ} (hf : AnalyticOnNhd ℂ f D) {t₀ : ℂ} {b ρ : ℝ} {r : ℕ}
    (hh : AnalyticAt ℂ h t₀) (hb : h t₀=(b:ℂ)) (hd : deriv h t₀≠0)
    (hu : AnalyticAt ℂ u t₀) (hn : u t₀≠0)
    (hside : ∀ᶠ t in 𝓝 t₀,t∈D ↔ 0<(h t).im)
    (hobs : ∀ᶠ t in 𝓝 t₀,t∈D → f t=u t*g (h t))
    (hρ : 0<ρ) (hjet : ∀ j≤r,∃ T : ℂ→ℂ,ContinuousOn T (ball (b:ℂ) ρ∩{z | 0≤z.im}) ∧
      EqOn T (iteratedDeriv j g) (ball (b:ℂ) ρ∩ISO.openUpper))
    (weight : ℂ→ℂ) (hweight : AnalyticAt ℂ weight t₀) :
    Quantitative.circleArcJets (fun t=>weight t*f t) D r := by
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
  refine physical_chart_transport (g:=g) (coord:=h) (pref:=fun w=>weight w*u w) (ψ:=ψ)
    hρ hjet hψ (hψ₀.symm ▸ hh) (hψ₀.symm ▸ hweight.mul hu) hinv hs ?_
  filter_upwards [hs,hψt.eventually hobs.eventually_nhds,hψt.eventually hu'.eventually_nhds,
    hψt.eventually hh.eventually_analyticAt,hψt.eventually hu.eventually_analyticAt,
    hψt.eventually hd'] with z hz he hn' hh' hu'' hd'' hi
  have hD' := hz.mpr hi
  have hEq : f=ᶠ[𝓝 (ψ z)] (fun w=>u w*g (h w)) :=
    (he.and (hD.mem_nhds hD')).mono fun _ hp=>hp.1 hp.2
  constructor
  · exact hEq.mono (fun w hw=>(congrArg (weight w*·) hw).trans (mul_assoc _ _ _).symm)
  · apply Negative.Transport.analytic_target_of_local_coordinate hh' hd''
      ((hf _ hD').div hu'' hn'.self_of_nhds)
    exact (hEq.and hn').mono (fun w hw=>by change f w/u w=g (h w);rw [hw.1];field_simp [hw.2])

end
end LinIsing.UISDC.FixedJets
