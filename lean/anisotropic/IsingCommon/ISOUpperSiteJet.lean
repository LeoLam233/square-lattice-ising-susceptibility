import IsingCommon.ISOSiteCauchy

/-! Each physical site jet takes its unrestricted upper limit on the
real cut. Local fixed-graph germs show that these boundary values vary
continuously with real energy and upper height simultaneously. -/
namespace LinIsing.ISO
noncomputable section
open Set Filter Complex Metric
open scoped Topology

theorem openUpper_open : IsOpen openUpper := isOpen_lt continuous_const continuous_im

theorem upper_trace_filter {z : ℂ} (hz : z.im=0) : (𝓝[openUpper] z).NeBot := by
  apply mem_closure_iff_nhdsWithin_neBot.mp
  rw [Metric.mem_closure_iff]
  intro r hr
  have he : (z.re:ℂ)=z := by apply Complex.ext <;> simp [hz]
  refine ⟨energyHeight z.re (r/2),?_,?_⟩
  · change 0<(energyHeight z.re (r/2)).im; rw [energyHeight_im]; linarith
  · calc
      dist z (energyHeight z.re (r/2)) = dist (energyHeight z.re 0) (energyHeight z.re (r/2)) := by rw [energyHeight_zero,he]
      _ < r := by rw [dist_energyHeight,zero_sub,abs_neg,abs_of_pos (half_pos hr)]; linarith

def upperJet (f : ℂ → ℂ) (j : ℕ) (z : ℂ) : ℂ :=
  if z.im=0 then limUnder (𝓝[openUpper] z) (iteratedDeriv j f) else iteratedDeriv j f z

theorem upperJet_from_germ {f g : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hg : AnalyticOnNhd ℂ g U) (he : EqOn g f (U ∩ openUpper)) (j : ℕ) :
    EqOn (upperJet f j) (iteratedDeriv j g) (U ∩ {z | 0≤z.im}) := by
  have heq (z : ℂ) (hz : z∈U ∩ openUpper) : iteratedDeriv j f z=iteratedDeriv j g z :=
    (show f =ᶠ[𝓝 z] g from Filter.eventually_of_mem ((hU.inter openUpper_open).mem_nhds hz) (fun _ h => (he h).symm)).iteratedDeriv_eq j
  intro z hz
  rcases eq_or_lt_of_le (show 0≤z.im from hz.2) with h0|hpos
  · let _ := upper_trace_filter h0.symm
    have hct : ContinuousAt (iteratedDeriv j g) z := by rw [iteratedDeriv_eq_iterate]; exact ((hg z hz.1).iterated_deriv j).continuousAt
    have ht : Tendsto (iteratedDeriv j f) (𝓝[openUpper] z) (𝓝 (iteratedDeriv j g z)) := by
      apply (hct.tendsto.mono_left nhdsWithin_le_nhds).congr'
      filter_upwards [self_mem_nhdsWithin (s:=openUpper),mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hz.1)] with t ht hu
      exact (heq t ⟨hu,ht⟩).symm
    simpa [upperJet,h0.symm] using ht.limUnder_eq
  · simpa [upperJet,hpos.ne'] using heq z ⟨hz.1,hpos⟩

theorem upperJet_site_value {n A B j : ℕ} {x y : ℝ} {w : ℂ} (h : siteJetValue n A B j x y w) :
    upperJet (siteCoefficient n A (B:ℤ)) j (energyHeight x y)=w := by
  by_cases hy : y=0
  · subst y; rw [energyHeight_zero]
    let _ := upper_trace_filter (z:=(x:ℂ)) (by simp)
    have hT : Tendsto (iteratedDeriv j (siteCoefficient n A (B:ℤ))) (𝓝[openUpper] (x:ℂ)) (𝓝 w) := by simpa [siteJetValue] using h
    simpa [upperJet] using hT.limUnder_eq
  · simpa only [upperJet,energyHeight_im,ite_eq_right hy] using (show w=iteratedDeriv j (siteCoefficient n A (B:ℤ)) (energyHeight x y) by simpa [siteJetValue,hy,energyHeight] using h).symm

theorem physical_site_upperJet_continuous {a b H : ℝ} (ha : 0<a) (hb : b<2) (n A B j : ℕ) :
    ContinuousOn (upperJet (siteCoefficient n A (B:ℤ)) j) (collar a b H) := by
  let f := siteCoefficient n A (B:ℤ)
  have hpu : AnalyticOnNhd ℂ f openUpper := (physical_site_analytic n A B).mono
    (fun z hz => Or.inl (show 0<z.im from hz).ne')
  obtain ⟨s,hs,hG⟩ := physical_site_disk_germs ha hb
  obtain ⟨R,hR,hA⟩ := hG s hs le_rfl
  intro z hz
  have hlocal : ∃ U : Set ℂ, IsOpen U ∧ z∈U ∧ ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g U ∧ EqOn g f (U ∩ openUpper) := by
    rcases eq_or_lt_of_le hz.2.1 with h0|hpos
    · have he : (z.re:ℂ)=z := by apply Complex.ext <;> simp [h0.symm]
      obtain ⟨hA',heq,_⟩ := hA z.re hz.1 0 ⟨neg_nonpos.mpr (Real.arccos_nonneg _),le_rfl⟩ n A B
      exact ⟨ball (z.re:ℂ) R,isOpen_ball,he ▸ mem_ball_self hR,_,hA',heq⟩
    · exact ⟨openUpper,openUpper_open,hpos,f,hpu,fun _ _ => rfl⟩
  obtain ⟨U,hU,hzU,g,hg,he⟩ := hlocal
  have hct : ContinuousAt (iteratedDeriv j g) z := by rw [iteratedDeriv_eq_iterate]; exact ((hg _ hzU).iterated_deriv j).continuousAt
  apply hct.continuousWithinAt.congr_of_eventuallyEq_of_mem _ hz
  filter_upwards [self_mem_nhdsWithin (s:=collar a b H),mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hzU)] with t ht hu
  exact upperJet_from_germ hU hg he j ⟨hu,ht.2.1⟩

end
end LinIsing.ISO
