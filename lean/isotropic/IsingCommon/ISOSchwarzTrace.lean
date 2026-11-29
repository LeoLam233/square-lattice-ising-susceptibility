import IsingCommon.ISORealAxisMorera
import IsingCommon.ISOSignedJets

/-! Schwarz reflection across an interval of zero upper trace.
The lower half is the conjugate of the upper analytic germ, and the
real segment has value zero. Morera is applied to these actual pieces. -/
namespace LinIsing.ISO
noncomputable section
open Set Filter Complex Metric
open scoped Topology ComplexConjugate

def zeroTraceReflection (F : ℂ → ℂ) (z : ℂ) : ℂ :=
  if 0<z.im then F z else if z.im<0 then conj (F (conj z)) else 0

theorem reflect_at_upper (F : ℂ → ℂ) {z : ℂ} (h : 0<z.im) : zeroTraceReflection F=ᶠ[𝓝 z] F := by
  filter_upwards [continuousAt_const.eventually_lt continuous_im.continuousAt h] with u hu
  simp [zeroTraceReflection,hu]

theorem reflect_at_lower (F : ℂ → ℂ) {z : ℂ} (h : z.im<0) : zeroTraceReflection F=ᶠ[𝓝 z] conj ∘ F ∘ conj := by
  filter_upwards [continuous_im.continuousAt.eventually_lt continuousAt_const h] with u hu
  simp [zeroTraceReflection,hu,hu.not_gt]

theorem reflect_continuous_on_axis {F : ℂ → ℂ} {x : ℝ} (h : Tendsto F (𝓝[openUpper] (x:ℂ)) (𝓝 0)) :
    ContinuousAt (zeroTraceReflection F) (x:ℂ) := by
  have h₀ : zeroTraceReflection F (x:ℂ)=0 := by simp [zeroTraceReflection]
  apply Metric.continuousAt_iff.mpr
  intro ε he
  obtain ⟨δ,hδ,hF⟩ := Metric.tendsto_nhdsWithin_nhds.mp h ε he
  refine ⟨δ,hδ,?_⟩
  intro z hz
  rw [h₀]
  by_cases hi : 0<z.im
  · rw [(reflect_at_upper F hi).self_of_nhds]
    exact hF hi hz
  · by_cases hn : z.im<0
    · rw [(reflect_at_lower F hn).self_of_nhds]
      have hd : dist (conj z) (x:ℂ)=dist z (x:ℂ) := by rw [dist_eq_norm,←Complex.conj_ofReal x,←map_sub,Complex.norm_conj,dist_eq_norm,Complex.conj_ofReal]
      have hh := hF (x:=conj z) (show conj z∈openUpper from by simpa [openUpper] using hn) (hd ▸ hz)
      simpa only [Function.comp_apply,dist_zero_right,Complex.norm_conj] using hh
    · simpa [zeroTraceReflection,hi,hn] using he

theorem schwarz_reflect_zero_trace {F : ℂ → ℂ} {x R : ℝ} (hR : 0<R)
    (hF : AnalyticOnNhd ℂ F (ball (x:ℂ) R∩openUpper))
    (hT : ∀ y : ℝ,(y:ℂ)∈ball (x:ℂ) R → Tendsto F (𝓝[openUpper] (y:ℂ)) (𝓝 0)) :
    EqOn F (fun _ => 0) (ball (x:ℂ) R∩openUpper) := by
  let U := ball (x:ℂ) R
  let H := zeroTraceReflection F
  have hconj {z : ℂ} (hz : z∈U) : conj z∈U := by
    change dist (conj z) (x:ℂ)<R
    rw [dist_eq_norm,←Complex.conj_ofReal x,←map_sub,Complex.norm_conj]
    simpa only [U,mem_ball,dist_eq_norm] using hz
  have hdiff (z : ℂ) (hz : z∈U) (hi : z.im≠0) : DifferentiableAt ℂ H z := by
    rcases lt_or_gt_of_ne hi with hl|hu
    · have hf := (hF (conj z) ⟨hconj hz,by simpa [openUpper] using hl⟩).differentiableAt.conj_conj
      have hf' : DifferentiableAt ℂ (conj ∘ F ∘ conj) z := by simpa only [Complex.conj_conj] using hf
      exact hf'.congr_of_eventuallyEq (reflect_at_lower F hl)
    · exact (hF z ⟨hz,hu⟩).differentiableAt.congr_of_eventuallyEq (reflect_at_upper F hu)
  have hC : ContinuousOn H U := by
    intro z hz
    by_cases hi : z.im=0
    · have hz' : (z.re:ℂ)=z := Complex.ext (by simp) (by simpa only [Complex.ofReal_im] using hi.symm)
      exact (hz' ▸ reflect_continuous_on_axis (hT z.re (hz' ▸ hz))).continuousWithinAt
    · exact (hdiff z hz hi).continuousAt.continuousWithinAt
  have HA := analytic_glue_real_axis isOpen_ball hC hdiff
  have hZ : EqOn H (fun _ => 0) U := by
    apply HA.eqOn_zero_of_preconnected_of_mem_closure (convex_ball _ _).isPreconnected (mem_ball_self hR)
    apply Metric.mem_closure_iff.mpr
    intro ε he
    let y := x+ε/2
    refine ⟨(y:ℂ),⟨by simp [H,zeroTraceReflection],?_⟩,?_⟩
    · intro h; have hr := congrArg Complex.re h; simp [y] at hr; linarith
    · rw [dist_eq_norm,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
      have hy : x-y= -(ε/2) := by dsimp [y]; ring
      rw [hy,abs_neg,abs_of_pos (half_pos he)]
      exact half_lt_self he
  intro z hz
  exact ((reflect_at_upper F hz.2).self_of_nhds).symm.trans (hZ hz.1)

end
end LinIsing.ISO
