import IsingCommon.ExactGerm

/-! Transfer of the leading logarithmic coefficient under a noncritical
holomorphic coordinate change, allowing either physical direction. -/
namespace LinIsing.ISO.Sharp
noncomputable section
open Complex Filter Set MeasureTheory Metric Asymptotics
open BoundaryJets.Appendix BoundaryJets.RadialContinuation
open IsingBulk.AnisoF002.NegativeHT.Angular
open LinIsing.UISDC.Radial.Chart
open scoped BigOperators Topology Real
variable {n m : ℕ} {x q : ℝ} {σ : Sign}
set_option maxHeartbeats 1000000
variable {S U : Set ℂ} {F G α φ : ℂ → ℂ} {A : ℂ} {k j : ℕ}
set_option backward.isDefEq.respectTransparency false

theorem limit_bound {L : ℂ} (h : Tendsto F (𝓝[S] 0) (𝓝 L)) :
    ∃ K : ℝ,∀ᶠ z in 𝓝[S] 0,‖F z‖≤K := by
  refine ⟨1+‖L‖,?_⟩
  filter_upwards [h.eventually (ball_mem_nhds L zero_lt_one)] with z hz
  exact (norm_le_norm_sub_add _ L).trans (add_le_add (by rw [←dist_eq_norm];exact hz.le) le_rfl)

theorem z_log {S : Set ℂ} (hs : S⊆slitPlane) :
    Tendsto (fun z:ℂ=>z*(Real.log ‖z‖:ℂ)) (𝓝[S] 0) (𝓝 0) := by
  have h := (tendsto_log_mul_rpow_nhdsGT_zero (show (0:ℝ)<1 by norm_num)).comp
    (norm_slit.mono_left (nhdsWithin_mono 0 hs))
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa only [Function.comp_def,Real.rpow_one,norm_mul,norm_real,Real.norm_eq_abs,
    abs_mul,abs_norm,abs_zero,mul_comm] using h.abs

theorem log_transfer {C : ℂ → ℂ} (hs : S⊆slitPlane)
    (hC : AnalyticAt ℂ C 0) (hφ : AnalyticAt ℂ φ 0) (h0 : φ 0=0) (h1 : deriv φ 0≠0) :
    ∃ v : ℂ,Tendsto (fun z=>C z*(Real.log ‖φ z‖:ℂ) - C 0*(Real.log ‖z‖:ℂ))
      (𝓝[S] 0) (𝓝 v) := by
  have hD := analyticAt_scalar_dslope hφ
  have hN : dslope φ 0 0≠0 := by rw [dslope_same];exact h1
  have hd := hD.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s:=S))
  have hl := continuous_ofReal.continuousAt.tendsto.comp (hd.norm.log (norm_ne_zero_iff.mpr hN))
  have hc := hC.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s:=S))
  have hv := (analyticAt_scalar_dslope hC).continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (s:=S))
  refine ⟨_,((hc.mul hl).add (hv.mul (z_log hs))).congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin,hd.eventually (eventually_ne_nhds hN)] with z hz hdz
  have hlog : Real.log ‖φ z‖ = Real.log ‖z‖ + Real.log ‖dslope φ 0 z‖ := by
    rw [scalar_dslope_decomposition φ z,h0,zero_add,norm_mul,
      Real.log_mul (norm_ne_zero_iff.mpr (slitPlane_ne_zero (hs hz))) (norm_ne_zero_iff.mpr hdz)]
  rw [hlog,ofReal_add,scalar_dslope_decomposition C z]
  simp only [Function.comp_apply]
  ring

theorem top_transfer {C : ℂ → ℂ} (hg : LogGerm U F k A) (hs : S⊆slitPlane)
    (hC : AnalyticAt ℂ C 0) (hφ : AnalyticAt ℂ φ 0) (h0 : φ 0=0) (h1 : deriv φ 0≠0)
    (ht : Tendsto φ (𝓝[S] 0) (𝓝[U] 0)) :
    ∃ K : ℝ,∀ᶠ z in 𝓝[S] 0,
      ‖C z*iteratedDeriv k F (φ z) - (k.factorial:ℂ)*(C 0*A)*(Real.log ‖z‖:ℂ)‖ ≤ K := by
  obtain ⟨v,hv⟩ := log_transfer hs hC hφ h0 h1
  let a := (k.factorial:ℂ)*A
  obtain ⟨B,hB⟩ := hg.top
  obtain ⟨D,hD⟩ := limit_bound (hC.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s:=S)))
  obtain ⟨M,hM⟩ := limit_bound (hv.const_mul a)
  refine ⟨D*|B|+M,?_⟩
  filter_upwards [ht.eventually hB,hD,hM] with z hBz hDz hMz
  have e : C z*iteratedDeriv k F (φ z) - (k.factorial:ℂ)*(C 0*A)*(Real.log ‖z‖:ℂ) =
      C z*(iteratedDeriv k F (φ z)-a*(Real.log ‖φ z‖:ℂ)) +
        a*(C z*(Real.log ‖φ z‖:ℂ)-C 0*(Real.log ‖z‖:ℂ)) := by unfold a;ring
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add ?_ hMz)
  rw [norm_mul]
  exact mul_le_mul hDz (hBz.trans (le_abs_self B)) (norm_nonneg _) ((norm_nonneg _).trans hDz)

end
end LinIsing.ISO.Sharp

