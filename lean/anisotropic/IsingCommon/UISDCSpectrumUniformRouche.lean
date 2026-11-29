import IsingCommon.UISDCSpectrumLocallyUniform
import IsingCommon.UISDCSpectrumRouche

/-! UISDC 806–811. Apply the locally uniform convergence of the original
family on a zero-free circle, using the positive minimum there as Rouché's
strict margin. -/
noncomputable section
namespace LinIsing.UISDC.SliceSpectrum
open Set Filter Metric
open scoped Topology

theorem physical_rouche_persistence {r : ℝ} {ab : ℝ × ℝ} {c : ℂ}
    (hc : equation r ab c = 0) {U : Set ℂ} (hU : U ∈ 𝓝 c) :
    ∀ᶠ uv in 𝓝 ab, ∃ z ∈ U, equation r uv z = 0 := by
  let f := equation r ab
  have hf : Differentiable ℂ f := equation_differentiable r ab
  have his : ∀ᶠ z in 𝓝[≠] c, f z ≠ 0 := by
    rcases (hf.analyticAt c).eventually_eq_zero_or_eventually_ne_zero with hzero | hn
    · have ha : AnalyticOnNhd ℂ f univ := fun w _ => hf.analyticAt w
      have he := ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        isPreconnected_univ (mem_univ c) hzero (mem_univ (0 : ℂ))
      simp [f] at he
    · exact hn
  rw [nhdsWithin, Filter.eventually_inf_principal] at his
  obtain ⟨R,hR,hsub⟩ := Metric.mem_nhds_iff.mp (inter_mem hU his)
  let ρ := R/2
  have hρ : 0 < ρ := half_pos hR
  have hsmall {z : ℂ} (hz : z ∈ closedBall c ρ) : z ∈ ball c R :=
    (mem_closedBall.mp hz).trans_lt (half_lt_self hR)
  have hboundary (z : ℂ) (hz : z ∈ sphere c ρ) : f z ≠ 0 := by
    apply (hsub (hsmall (sphere_subset_closedBall hz))).2
    intro he
    subst z
    have h := mem_sphere.mp hz
    exact hρ.ne (by simpa using h)
  obtain ⟨w,hw,hmin⟩ := (isCompact_sphere c ρ).exists_isMinOn
    (NormedSpace.sphere_nonempty.mpr hρ.le) hf.continuous.norm.continuousOn
  have hl := equation_locally_uniform r (tendsto_id : Tendsto id (𝓝 ab) (𝓝 ab))
  have hcompact := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact
    (isCompact_sphere c ρ)).mp hl.tendstoLocallyUniformlyOn
  have hclose := Metric.tendstoUniformlyOn_iff.mp hcompact ‖f w‖ (norm_pos_iff.mpr (hboundary w hw))
  filter_upwards [hclose] with uv huv
  obtain ⟨z,hz,he⟩ := rouche_zero_in_ball hρ hf (equation_differentiable r uv) hc
    (fun z hz => by
      have h : dist (equation r uv z) (f z) < ‖f w‖ := (dist_comm _ _).trans_lt (huv z hz)
      rw [dist_eq_norm] at h
      exact h.trans_le (hmin hz))
  exact ⟨z,(hsub (hsmall (ball_subset_closedBall hz))).1,he⟩

end LinIsing.UISDC.SliceSpectrum
