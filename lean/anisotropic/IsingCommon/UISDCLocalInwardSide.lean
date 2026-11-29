import IsingCommon.UISDCLocalPhysicalJetSum

/-! Normal convergence and holomorphy on the actual inward component
Im(B(t)t)>0, in one common radius for each allowed parameter compact. -/
namespace LinIsing.UISDC.Negative
noncomputable section
open Set Filter Complex Metric MeasureTheory BoundaryJets.Tails
open scoped Topology BigOperators

theorem minimum_inward_dispersion (φ : ℝ) (B : ℂ→ℂ) {t : ℂ} (hin : 0<(B t*t).im) (hi : (B t).im<0) :
    ∃ c>0,∀ q : ℝ,|q|≤Real.pi → c≤(edgeDispersion φ B t (q:ℂ)).re := by
  let g := fun q : ℝ => (edgeDispersion φ B t (q:ℂ)).re
  have hq (q : ℝ) : ContinuousAt g q := by
    have hw : Continuous (fun q : ℝ => edgeSpectral φ B t (q:ℂ)) := by unfold edgeSpectral;fun_prop
    have h := (physical_upper_root (positive_energy_inward φ B hin hi q)).2.2.2.continuousAt
    exact Complex.continuous_re.continuousAt.comp (h.comp (f:=fun q : ℝ => edgeSpectral φ B t (q:ℂ)) hw.continuousAt)
  have hc : ContinuousOn g (Icc (-Real.pi) Real.pi) := fun q _ => (hq q).continuousWithinAt
  obtain ⟨q,hq',hqmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr (by linarith only [Real.pi_pos])) hc
  exact ⟨g q,(all_inward_angular_roots φ B hin hi q).2,fun x hx => hqmin (abs_le.mp hx)⟩

theorem local_inward_angular_disk {s : ℕ} {F : Family s} (hF : Admissible F)
    {K : Set (Fin s→ℂ)} (hK : IsCompact K) (hsub : K⊆parameterSet F) :
    ∃ r>0,r≤F.radius ∧ ∀ η∈K,∀ t∈inwardDomain F η r,
      ∃ ρ>0,∃ b>0,closedBall t ρ⊆ball (0:ℂ) r ∧
      (∀ z∈closedBall t ρ,0<(F.chart z η*z).im ∧ (F.chart z η).im<0) ∧
      ∀ q : ℝ,|q|≤Real.pi →
        let g := fun z : ℂ => edgeDispersion (phase F) (fun u => F.chart u η) z (q:ℂ)
        AnalyticOnNhd ℂ g (closedBall t ρ) ∧ ∀ z∈closedBall t ρ,b≤(g z).re := by
  obtain ⟨R,hR,C,hC,hd⟩ := physical_global_dispersion hF hK hsub
  obtain ⟨β,hβ,W,hW,hm⟩ := compact_chart_imaginary_margin hF hK hsub
  have hF' := hF
  obtain ⟨_,_,_,_,_,hρ,_⟩ := hF'
  let r := min R (min W F.radius)
  have hr : 0<r := lt_min hR (lt_min hW hρ)
  have hr' : r≤F.radius := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨r,hr,hr',?_⟩
  intro η hη t ht
  let B := fun z : ℂ => F.chart z η
  have htr : t∈ball (0:ℂ) r := by simpa only [mem_ball,dist_zero_right] using ht.1
  have hR' : r≤R := min_le_left _ _
  have hB : ContinuousAt B t := (chart_slice_differentiable hF (hsub hη) (ball_subset_ball hr' htr)).continuousAt
  have hβt : (B t).im<0 := (hm η hη t (ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) htr)).trans_lt (neg_lt_zero.mpr hβ)
  obtain ⟨c,hc,hc'⟩ := minimum_inward_dispersion (phase F) B ht.2 hβt
  have hcont : ContinuousAt (fun z : ℂ => (B z*z).im) t := Complex.continuous_im.continuousAt.comp (hB.mul continuousAt_id)
  have him : ContinuousAt (fun z : ℂ => (B z).im) t := Complex.continuous_im.continuousAt.comp hB
  have hneigh : ∀ᶠ z in 𝓝 t,z∈ball (0:ℂ) r ∧ 0<(B z*z).im ∧ (B z).im<0 := by
    filter_upwards [isOpen_ball.mem_nhds htr,hcont.eventually (Ioi_mem_nhds ht.2),him.eventually (Iio_mem_nhds hβt)] with z hz hi hb
    exact ⟨hz,hi,hb⟩
  obtain ⟨w,hw,hW'⟩ := Metric.mem_nhds_iff.mp hneigh
  let ρ := min (w/2) (c/(2*C))
  have hρ : 0<ρ := lt_min (half_pos hw) (by positivity)
  have hsmall : closedBall t ρ⊆ball t w := closedBall_subset_ball ((min_le_left _ _).trans_lt (half_lt_self hw))
  have hdom {z : ℂ} (hz : z∈closedBall t ρ) := hW' (hsmall hz)
  have htemp {z : ℂ} (hz : z∈closedBall t ρ) := ball_subset_closedBall (ball_subset_ball hR' (hdom hz).1)
  refine ⟨ρ,hρ,c/2,half_pos hc,fun _ hz => (hdom hz).1,fun _ hz => (hdom hz).2,?_⟩
  intro q hq
  let g := fun z : ℂ => edgeDispersion (phase F) B z (q:ℂ)
  obtain ⟨ha,_,hl⟩ := hd η hη q hq
  refine ⟨fun z hz => ha z (htemp hz),?_⟩
  intro z hz
  have h := hl t (htemp (mem_closedBall_self hρ.le)) z (htemp hz)
  have hh := Complex.abs_re_le_norm (g z-g t)
  rw [Complex.sub_re] at hh
  have he : ‖z-t‖≤c/(2*C) := (mem_closedBall_iff_norm.mp hz).trans (min_le_right _ _)
  have hb := (le_div_iff₀ (show 0<2*C by positivity)).mp he
  change c/2≤(g z).re
  linarith only [h,hh,neg_abs_le ((g z).re-(g t).re),hc' q hq,hb]

end
end LinIsing.UISDC.Negative
