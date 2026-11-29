import IsingCommon.UISDCLocalNegativeTargets

/-! The physical-side condition on the actual negative edge coordinate,
lines 2126–2143. -/

namespace LinIsing.UISDC.Negative
noncomputable section
open Filter Set Complex
open scoped Topology

theorem parameterSet_isOpen {d : Nat} (D : Family d) : IsOpen (parameterSet D) := by
  exact isOpen_set_pi Set.finite_univ (fun _ _ => Metric.isOpen_ball)

theorem chart_continuousAt_zero {d : Nat} {D : Family d} (hD : Admissible D)
    {η : Fin d → ℂ} (hη : η ∈ parameterSet D) :
    ContinuousAt (fun t => D.chart t η) 0 := by
  obtain ⟨_,_,_,_,_,hr,_,hhol,_,_⟩ := hD
  have hmem : ((0 : ℂ),η) ∈ (Metric.ball 0 D.radius) ×ˢ parameterSet D :=
    ⟨Metric.mem_ball_self hr,hη⟩
  have hop : IsOpen ((Metric.ball (0 : ℂ) D.radius) ×ˢ parameterSet D) :=
    Metric.isOpen_ball.prod (parameterSet_isOpen D)
  have hj := hhol.continuousOn.continuousAt (hop.mem_nhds hmem)
  exact ContinuousAt.comp (f := fun t : ℂ => (t,η))
    (g := fun z : ℂ × (Fin d → ℂ) => D.chart z.1 z.2) hj
    (continuousAt_id.prodMk continuousAt_const)

theorem negative_real_ray_enters {d : Nat} {D : Family d} (hD : Admissible D)
    {η : Fin d → ℂ} (hη : η ∈ parameterSet D) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ (ε : ℝ) in 𝓝[>] (0 : ℝ), -(ε : ℂ) ∈ inwardDomain D η r := by
  have hcont := chart_continuousAt_zero hD hη
  obtain ⟨_,_,_,_,_,_,_,_,_,β,hβ,hmargin⟩ := hD
  have hneg : (D.chart 0 η).im < 0 := lt_of_le_of_lt (hmargin η hη) (neg_lt_zero.mpr hβ)
  have him : ContinuousAt (fun ε : ℝ => (D.chart (-(ε:ℂ)) η).im) 0 := by
    have hc : ContinuousAt (fun ε : ℝ => -(ε:ℂ)) 0 := by fun_prop
    have hbase : ContinuousAt (fun z => D.chart z η) (-((0:ℝ):ℂ)) := by simpa using hcont
    exact ContinuousAt.comp (f := fun ε : ℝ => D.chart (-(ε:ℂ)) η)
      (g := Complex.im) Complex.continuous_im.continuousAt
      (ContinuousAt.comp (f := fun ε : ℝ => -(ε:ℂ)) (g := fun z => D.chart z η) hbase hc)
  have hz : (D.chart (-(0:ℂ)) η).im < 0 := by simpa using hneg
  have he : ∀ᶠ ε : ℝ in 𝓝 0, (D.chart (-(ε:ℂ)) η).im < 0 := him.eventually_lt continuousAt_const hz
  filter_upwards [he.filter_mono nhdsWithin_le_nhds,
    (eventually_lt_nhds hr).filter_mono (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0),
    self_mem_nhdsWithin] with ε hI hsmall hpos
  change 0 < ε at hpos
  refine ⟨?_,?_⟩
  · simpa [norm_neg, abs_of_pos hpos] using hsmall
  · simpa only [Complex.mul_im, Complex.neg_im, Complex.ofReal_im, neg_zero,
      mul_zero, Complex.neg_re, Complex.ofReal_re, zero_add] using
      mul_pos_of_neg_of_neg hI (neg_lt_zero.mpr hpos)

end
end LinIsing.UISDC.Negative
