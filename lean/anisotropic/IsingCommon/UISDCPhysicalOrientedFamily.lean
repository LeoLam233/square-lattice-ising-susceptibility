import IsingCommon.UISDCLocalPhysicalTraceChart
import IsingCommon.UISDCLocalCouplingFactor

/-! Construct the physical d=0 collar from the actual noncritical edge
coordinate, retaining the sign, its open real interval and its log sheet. -/
namespace LinIsing.UISDC.PhysicalBoundary
noncomputable section
open Set Filter Metric Complex Negative Negative.Transport
open scoped Topology

def orientedSingleton (neg : Bool) (b δ : ℝ) (A : ℂ→ℂ) (sheet : ℤ) : Collar.Family 0 :=
  {singletonCollar b δ A sheet with negativeEndpoint:=neg}

theorem oriented_singleton_admissible (neg : Bool) (sheet : ℤ) {b : ℝ} (hb : b∈Ioo (-1:ℝ) 1)
    {A : ℂ→ℂ} (ha : AnalyticAt ℂ A (b:ℂ)) (hi : 0<(if neg then -1 else 1:ℝ)*(A b).im) :
    ∃ δ>0,Collar.Admissible (orientedSingleton neg b δ A sheet) := by
  let s:ℝ:=if neg then -1 else 1
  let β:=s*(A b).im/2
  have hβ : 0<β:=half_pos hi
  have hM : β<s*(A b).im:=half_lt_self hi
  have hmargin:=((continuousAt_const (y:=s)).mul (continuous_im.continuousAt.comp ha.continuousAt)).eventually (Ioi_mem_nhds hM)
  have hnorm:=ha.continuousAt.norm.eventually (Iio_mem_nhds (show ‖A b‖<‖A b‖+1 by linarith))
  obtain ⟨r,hr,H⟩:=Metric.mem_nhds_iff.mp (ha.eventually_analyticAt.and (hmargin.and hnorm))
  let δ:=min (r/2) (min ((b+1)/2) ((1-b)/2))
  have hd : 0<δ:=lt_min (half_pos hr) (lt_min (by linarith only [hb.1]) (by linarith only [hb.2]))
  have h₁ : δ≤r/2:=min_le_left _ _
  have h₂ : δ≤(b+1)/2:=(min_le_right _ _).trans (min_le_left _ _)
  have h₃ : δ≤(1-b)/2:=(min_le_right _ _).trans (min_le_right _ _)
  have hreal {x : ℝ} (hx : x∈Icc (b-δ) (b+δ)) : (x:ℂ)∈ball (b:ℂ) r := by
    rw [mem_ball,Complex.isometry_ofReal.dist_eq,Real.dist_eq,abs_lt]
    exact ⟨by linarith only [hx.1,h₁,hr],by linarith only [hx.2,h₁,hr]⟩
  let U:=(ball (b:ℂ) r)×ˢ(univ:Set (Fin 0→ℂ))
  refine ⟨δ,hd,?_,?_,?_,(fun i=>Fin.elim0 i),⟨U,isOpen_ball.prod isOpen_univ,?_,?_,‖A b‖+1,?_⟩,β,hβ,?_⟩
  · change -1<b-δ;linarith only [hb.1,h₂]
  · change b-δ≤b+δ;linarith only [hd]
  · change b+δ<1;linarith only [hb.2,h₃]
  · rintro ⟨x,u⟩ ⟨⟨v,hv,rfl⟩,_⟩
    exact ⟨hreal hv,mem_univ _⟩
  · intro x hx
    exact ((H hx.1).1.differentiableAt.comp x differentiableAt_fst).differentiableWithinAt
  · intro x hx;exact (H hx.1).2.2.le
  · intro x hx _ _;exact (H (hreal hx)).2.1.le

theorem oriented_curve_family (neg : Bool) (sheet : ℤ) {t₀ : ℂ} {b : ℝ} (hb : b∈Ioo (-1:ℝ) 1)
    {B h : ℂ→ℂ} (hB : AnalyticAt ℂ B t₀) (hh : AnalyticAt ℂ h t₀) (he : h t₀=(b:ℂ))
    (hd : deriv h t₀≠0) (hi : 0<(if neg then -1 else 1:ℝ)*(B t₀).im) :
    ∃ F : Collar.Family 0,Collar.Admissible F ∧ F.negativeEndpoint=neg ∧ F.logSheet=sheet ∧
      b∈Ioo F.a F.b ∧ (∀ u : Fin 0→ℂ,u∈Collar.parameterSet F) ∧
      ∀ u : Fin 0→ℂ,∀ᶠ t in 𝓝 t₀,F.chart (h t) u=B t := by
  let H:=hh.hasStrictDerivAt
  let φ:=H.localInverse _ _ _ hd
  have hφ : AnalyticAt ℂ φ (b:ℂ):=he ▸ hh.analyticAt_localInverse hd
  have hl : ∀ᶠ t in 𝓝 t₀,φ (h t)=t:=H.eventually_left_inverse hd
  have hφ₀ : φ b=t₀:=by simpa only [he] using hl.self_of_nhds
  let A:=B∘φ
  have ha : AnalyticAt ℂ A (b:ℂ):=hB.comp_of_eq hφ hφ₀
  obtain ⟨δ,hδ,hF⟩:=oriented_singleton_admissible neg sheet hb ha (by simpa only [A,Function.comp_apply,hφ₀] using hi)
  refine ⟨orientedSingleton neg b δ A sheet,hF,rfl,rfl,?_,fun _ i _=>Fin.elim0 i,fun _=>hl.mono (fun t ht=>congrArg B ht)⟩
  change b-δ<b ∧ b<b+δ
  constructor <;> linarith only [hδ]

end
end LinIsing.UISDC.PhysicalBoundary
