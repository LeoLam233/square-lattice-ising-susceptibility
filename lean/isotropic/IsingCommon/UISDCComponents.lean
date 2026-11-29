import IsingCommon.UISDCDomainTopology
import IsingCommon.UISDCExternalSite

/-! The physical components identified using both inclusions of the finite
frontiers, the physical real points, and the two original contractions. -/
noncomputable section
namespace LinIsing.UISDC.Components
open Set Filter DomainTopology
open scoped Topology

private def weakH : Set Coupling := {K | |(z K).im| ≤ Real.pi/2 ∧ |(w K).im| ≤ Real.pi/2 ∧
    Real.cosh (z K).re * Real.tanh |(w K).re| ≤ Real.cos (z K).im ∧
    Real.cosh (w K).re * Real.tanh |(z K).re| ≤ Real.cos (w K).im}
private def weakL : Set Coupling := {K | 0 ≤ (z K).re ∧ 0 ≤ (w K).re ∧
    |Real.cos (z K).im| ≤ Real.cosh (z K).re*Real.tanh (w K).re ∧
    |Real.cos (w K).im| ≤ Real.cosh (w K).re*Real.tanh (z K).re}

private theorem weakH_closed : IsClosed weakH := by
  unfold weakH
  apply IsClosed.inter
  · exact isClosed_le (Complex.continuous_im.comp z_continuous).abs continuous_const
  apply IsClosed.inter
  · exact isClosed_le (Complex.continuous_im.comp w_continuous).abs continuous_const
  exact (isClosed_le ((Real.continuous_cosh.comp (Complex.continuous_re.comp z_continuous)).mul
    (real_tanh_continuous.comp (Complex.continuous_re.comp w_continuous).abs))
    (Real.continuous_cos.comp (Complex.continuous_im.comp z_continuous))).inter
    (isClosed_le ((Real.continuous_cosh.comp (Complex.continuous_re.comp w_continuous)).mul
    (real_tanh_continuous.comp (Complex.continuous_re.comp z_continuous).abs))
    (Real.continuous_cos.comp (Complex.continuous_im.comp w_continuous)))

private theorem weakL_closed : IsClosed weakL := by
  unfold weakL
  apply IsClosed.inter
  · exact isClosed_le continuous_const (Complex.continuous_re.comp z_continuous)
  apply IsClosed.inter
  · exact isClosed_le continuous_const (Complex.continuous_re.comp w_continuous)
  exact (isClosed_le (Real.continuous_cos.comp (Complex.continuous_im.comp z_continuous)).abs
    ((Real.continuous_cosh.comp (Complex.continuous_re.comp z_continuous)).mul
      (real_tanh_continuous.comp (Complex.continuous_re.comp w_continuous)))).inter
    (isClosed_le (Real.continuous_cos.comp (Complex.continuous_im.comp w_continuous)).abs
    ((Real.continuous_cosh.comp (Complex.continuous_re.comp w_continuous)).mul
      (real_tanh_continuous.comp (Complex.continuous_re.comp z_continuous))))

private theorem factor_of_square {x u y : ℝ} (h : Real.cos y^2=(Real.cosh x*Real.tanh u)^2) :
    Real.cosh u^2*Real.cos y^2-Real.cosh x^2*Real.sinh u^2=0 := by
  rw [Real.tanh_eq_sinh_div_cosh,mul_pow,div_pow] at h
  field_simp [(Real.cosh_pos u).ne'] at h
  linear_combination h

private theorem strict_high {x u y : ℝ} (h : Real.cosh x*Real.tanh |u| ≤ Real.cos y)
    (hn : Real.cosh u^2*Real.cos y^2-Real.cosh x^2*Real.sinh u^2≠0) :
    Real.cosh x*Real.tanh |u| < Real.cos y := by
  apply lt_of_le_of_ne h
  intro e
  apply hn
  apply factor_of_square
  rw [← e]
  rcases le_total 0 u with hu | hu
  · rw [abs_of_nonneg hu]
  · rw [abs_of_nonpos hu,Real.tanh_neg]; ring

private theorem strict_low {x u y : ℝ} (h : |Real.cos y| ≤ Real.cosh x*Real.tanh u)
    (hn : Real.cosh u^2*Real.cos y^2-Real.cosh x^2*Real.sinh u^2≠0) :
    |Real.cos y| < Real.cosh x*Real.tanh u := by
  apply lt_of_le_of_ne h
  intro e
  exact hn (factor_of_square (by rw [←e,sq_abs]))

private theorem strict_strip {x u y : ℝ} (hy : |y|≤Real.pi/2)
    (h : Real.cosh x*Real.tanh |u| < Real.cos y) : |y| < Real.pi/2 := by
  apply lt_of_le_of_ne hy
  intro e
  have htan : 0≤Real.tanh |u| := by simpa only [Real.tanh_zero] using Profiles.tanh_strictMono.monotone (abs_nonneg u)
  have hcos : Real.cos y =0 := by rw [← Real.cos_abs y,e,Real.cos_pi_div_two]
  linarith [mul_nonneg (Real.cosh_pos x).le htan]

theorem high_frontier_spectral {K : Coupling} (h : K∈frontier domainH) : K∈spectrum := by
  apply Endpoint.endpoint_mem_spectrum
  by_contra hn
  have hn₁ := left_ne_zero_of_mul hn
  have hn₂ := right_ne_zero_of_mul hn
  have hs : domainH ⊆ weakH := fun _ hJ => ⟨hJ.1.le,hJ.2.1.le,hJ.2.2.1.le,hJ.2.2.2.le⟩
  have weak : K∈weakH := closure_minimal hs weakH_closed h.1
  have h₁ := strict_high weak.2.2.1 hn₁
  have h₂ := strict_high weak.2.2.2 hn₂
  apply h.2
  rw [high_open.interior_eq]
  exact ⟨strict_strip weak.1 h₁,strict_strip weak.2.1 h₂,h₁,h₂⟩

theorem low_frontier_spectral {K : Coupling} (h : K∈frontier domainL) : K∈spectrum := by
  apply Endpoint.endpoint_mem_spectrum
  by_contra hn
  have hn₁ := left_ne_zero_of_mul hn
  have hn₂ := right_ne_zero_of_mul hn
  have hs : domainL ⊆ weakL := fun _ hJ => ⟨hJ.1.le,hJ.2.1.le,hJ.2.2.1.le,hJ.2.2.2.le⟩
  have weak : K∈weakL := closure_minimal hs weakL_closed h.1
  have h₁ := strict_low weak.2.2.1 hn₁
  have h₂ := strict_low weak.2.2.2 hn₂
  apply h.2
  rw [low_open.interior_eq]
  refine ⟨lt_of_le_of_ne weak.1 ?_,lt_of_le_of_ne weak.2.1 ?_,h₁,h₂⟩
  · intro e
    rw [← e,Real.tanh_zero,mul_zero] at h₂
    exact (abs_nonneg _).not_gt h₂
  · intro e
    rw [← e,Real.tanh_zero,mul_zero] at h₁
    exact (abs_nonneg _).not_gt h₁

theorem real_point_mem (phase : Phase) {x y : ℝ} (h : realPhase phase x y) :
    ((x:ℂ),(y:ℂ)) ∈ phaseDomain phase := by
  have hx : 0<2*x := by linarith [h.1]
  have hy : 0<2*y := by linarith [h.2.1]
  cases phase with
  | high =>
    have hm := (high_real_iff hx hy).2 h.2.2.2
    simpa [phaseDomain] using hm
  | low =>
    have hm := (low_real_iff hx hy).2 h.2.2
    simpa [phaseDomain] using hm

theorem real_point_out (phase : Phase) {x y : ℝ} (h : realPhase phase x y) :
    ((x:ℂ),(y:ℂ)) ∉ spectrum := by
  rintro ⟨a,ha,b,hb,he⟩
  have hg := External.realW_gt_one phase h 0
  unfold External.realW at hg
  rw [Real.cos_zero,mul_one,lt_div_iff₀ (Real.sinh_pos_iff.mpr (show 0<2*x by linarith [h.1])),one_mul] at hg
  have he' : Real.cosh (2*x)*Real.cosh (2*y) = Real.sinh (2*x)*a+Real.sinh (2*y)*b := by
    apply Complex.ofReal_injective
    convert he using 1 <;> push_cast <;> rfl
  have hx : 0 ≤ Real.sinh (2*x) := Real.sinh_nonneg_iff.mpr (by linarith [h.1])
  have hy : 0 ≤ Real.sinh (2*y) := Real.sinh_nonneg_iff.mpr (by linarith [h.2.1])
  nlinarith [mul_le_mul_of_nonneg_left ha.2 hx,mul_le_mul_of_nonneg_left hb.2 hy]

private theorem component_of_two_boundaries {D : Set Coupling} (op : IsOpen D)
    (conn : IsPreconnected D) (fD : frontier D ⊆ spectrum) (hfront : Disjoint D (frontier spectrum))
    {K : Coupling} (mem : K∈D) (out : K∉spectrum) :
    D=connectedComponentIn spectrumᶜ K := by
  have cover : D⊆interior spectrum ∪ spectrumᶜ := by
    intro J hJ
    by_cases h : J∈spectrum
    · left
      by_contra h'
      exact Set.disjoint_left.mp hfront hJ ⟨subset_closure h,h'⟩
    · exact Or.inr h
  have hd : Disjoint (interior spectrum) spectrumᶜ := by
    exact Set.disjoint_left.mpr (fun _ h h' => h' (interior_subset h))
  have exc : D ⊆ spectrumᶜ := (IsPreconnected.subset_or_subset isOpen_interior
    Frontier.spectrum_isClosed.isOpen_compl hd cover conn).resolve_left (fun ht => out (interior_subset (ht mem)))
  apply Set.Subset.antisymm (conn.subset_connectedComponentIn mem exc)
  apply isPreconnected_connectedComponentIn.subset_of_closure_inter_subset op
  · exact ⟨K,mem_connectedComponentIn (exc mem),mem⟩
  · rintro J ⟨hc,hJ⟩
    by_contra hnot
    exact (connectedComponentIn_subset spectrumᶜ K hJ) (fD ⟨hc,fun hi => hnot (interior_subset hi)⟩)

theorem physical_component (phase : Phase) {x y : ℝ} (h : realPhase phase x y) :
    phaseDomain phase=connectedComponentIn spectrumᶜ ((x:ℂ),(y:ℂ)) := by
  have m := real_point_mem phase h
  have o := real_point_out phase h
  cases phase with
  | high =>
    let _ : ContractibleSpace ↥domainH := high_contractible
    apply component_of_two_boundaries high_open (isPreconnected_iff_preconnectedSpace.mpr inferInstance)
      (fun _ => high_frontier_spectral) _ m o
    exact Set.disjoint_left.mpr (fun _ hK hf => (mul_pos (endpoint_factors_pos_of_high hK).1
      (endpoint_factors_pos_of_high hK).2).ne' (Frontier.frontier_endpoint hf))
  | low =>
    let _ : ContractibleSpace ↥domainL := low_contractible
    apply component_of_two_boundaries low_open (isPreconnected_iff_preconnectedSpace.mpr inferInstance)
      (fun _ => low_frontier_spectral) _ m o
    exact Set.disjoint_left.mpr (fun _ hK hf => (mul_pos_of_neg_of_neg (endpoint_factors_neg_of_low hK).1
      (endpoint_factors_neg_of_low hK).2).ne' (Frontier.frontier_endpoint hf))

end LinIsing.UISDC.Components
