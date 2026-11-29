import IsingCommon.UISDCPositivePrefactor

/-! Original 1741–1754, using u as the coordinate on the given actual
nonramified curve. The printed branch and its physical multiplier are retained. -/
namespace LinIsing.UISDC.PhysicalBoundary
noncomputable section
open Set Filter Metric Complex Negative Negative.Transport Noncollinear Targets
open scoped Topology
set_option backward.isDefEq.respectTransparency false

theorem positive_transverse_leading (phase : Phase) {p r : ℕ} (hp : p.Prime) (ho : Odd p)
    (hr : 0<r) (hrp : 2*r<p) (sheet : ℤ) {V : ℂ→Coupling} {t₀ : ℂ} (hV : AnalyticAt ℂ V t₀)
    (hK : V t₀∈frontier (phaseDomain phase)) (hS : S (V t₀)≠0) (hprod : LinIsing.UISDC.p (V t₀)^2≠1)
    (hI : 0<(Frontier.ratioB (V t₀)).im) :
    let φ:=2*Real.pi*r/p
    let b:=Real.cos φ
    let n:=if oddPhase phase then p else 2*p
    let k:=⌊alpha n⌋₊
    let v:=(k:ℝ)+1-alpha n
    let h:=fun t=>Frontier.ratioC (V t)-Frontier.ratioB (V t)
    h t₀=(b:ℂ) → deriv h t₀≠0 →
    ∃ ψ : ℂ→ℂ,AnalyticAt ℂ ψ (b:ℂ) ∧ ψ b=t₀ ∧ (∀ᶠ t in 𝓝 t₀,ψ (h t)=t) ∧
      (∀ᶠ z in 𝓝 (b:ℂ),h (ψ z)=z) ∧ ∃ F : Collar.Family 0,Collar.Admissible F ∧ F.logSheet=sheet ∧
      F.negativeEndpoint=false ∧ (∀ᶠ z in 𝓝 (b:ℂ),F.chart z Fin.elim0=Frontier.ratioB (V (ψ z))) ∧
      angularFactor phase sheet (V t₀)*leadingPeriod F Fin.elim0 n φ≠0 ∧
      Tendsto (fun e : ℝ=>((e:ℂ)*I)^(v:ℂ)*iteratedDeriv k (susceptibility phase∘(V∘ψ)) ((b:ℂ)+(e:ℂ)*I))
        (𝓝[>] 0) (𝓝 (angularFactor phase sheet (V t₀)*leadingPeriod F Fin.elim0 n φ)) := by
  intro φ b n k v h he hd
  obtain ⟨ha,ht,hn⟩:=physical_coordinate_analytics (V t₀)
  have hH : AnalyticAt ℂ h t₀:=((hn.div ha hS).comp hV).sub ((ht.div ha hS).comp hV)
  let D:=hH.hasStrictDerivAt
  let ψ:=D.localInverse h (deriv h t₀) t₀ hd
  have hleft : ∀ᶠ t in 𝓝 t₀,ψ (h t)=t:=D.eventually_left_inverse hd
  have hbase : ψ b=t₀:=by simpa only [he] using hleft.self_of_nhds
  have hright : ∀ᶠ z in 𝓝 (b:ℂ),h (ψ z)=z:=he ▸ D.eventually_right_inverse hd
  have hψ : AnalyticAt ℂ ψ (b:ℂ):=he ▸ hH.analyticAt_localInverse hd
  have hW : AnalyticAt ℂ (V∘ψ) (b:ℂ):=hV.comp_of_eq hψ hbase
  have hWB : (V∘ψ) b=V t₀:=congrArg V hbase
  obtain ⟨F,hF,hneg,hsh,hFB,hN,HL⟩:=positive_physical_chart_limit phase hp ho hr hrp sheet hW
    (hWB ▸ hK) (hWB ▸ hS) (hWB ▸ hprod) (hWB ▸ hI) hright
  refine ⟨ψ,hψ,hbase,hleft,hright,F,hF,hsh,hneg,hFB,?_,?_⟩
  · rw [←hWB];exact hN
  · rw [←hWB];exact HL

end
end LinIsing.UISDC.PhysicalBoundary
