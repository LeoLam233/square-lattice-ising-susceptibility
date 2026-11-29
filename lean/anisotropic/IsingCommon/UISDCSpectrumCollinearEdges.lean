import IsingCommon.UISDCSpectrumSet

/-! UISDC 831–841. At nonzero real part, the fiber of a rank-one spectral
point hits both coordinate edges. The face proof used here moves along
the real kernel and rules out the opposite edge of the same coordinate. -/
noncomputable section
namespace LinIsing.UISDC.SliceSpectrum
open Set Filter Lines RegularFace
open scoped Topology

private theorem first_forces_second {K : Coupling} (hx : (z K).re ≠ 0) (hu : (w K).re ≠ 0)
    (hcol : (Frontier.ratioB K).im = 0) (hfirst : F₁ K = 0) : F₂ K = 0 := by
  by_contra hsecond
  obtain ⟨b,hb,a,ha,he⟩ := (first_factor_incidence K).mp hfirst
  exact noncollinear_on_first hx hu hsecond ha hb he hcol

theorem collinear_both_edges {K : Coupling} (hx : (z K).re ≠ 0) (hu : (w K).re ≠ 0)
    (hcol : (Frontier.ratioB K).im = 0) (hK : K ∈ spectrum) : F₁ K = 0 ∧ F₂ K = 0 := by
  obtain ⟨a,ha,b,hb,he⟩ := hK
  rcases mul_eq_zero.mp (Frontier.rank_deficient_endpoint ha hb he (Or.inr hcol)) with h | h
  · exact ⟨h, first_forces_second hx hu hcol h⟩
  · have hswap : (Frontier.ratioB K.swap).im = 0 := by
      change (T K / S K).im = 0 at hcol
      change (S K / T K).im = 0
      rw [← inv_div, Complex.inv_im, hcol]
      simp
    exact ⟨first_forces_second (K := K.swap) hu hx hswap h, h⟩

theorem double_edge_unit_norm {K : Coupling} (hf : F₁ K = 0) (hg : F₂ K = 0) : ‖p K‖ = 1 := by
  let x := (z K).re
  let u := (w K).re
  let y := (z K).im
  let v := (w K).im
  change Real.cosh u ^ 2 * Real.cos y ^ 2 - Real.cosh x ^ 2 * Real.sinh u ^ 2 = 0 at hf
  change Real.cosh x ^ 2 * Real.cos v ^ 2 - Real.cosh u ^ 2 * Real.sinh x ^ 2 = 0 at hg
  have hx : Real.cosh x ^ 2 ≠ 0 := pow_ne_zero 2 (Real.cosh_pos x).ne'
  have hu : Real.cosh u ^ 2 ≠ 0 := pow_ne_zero 2 (Real.cosh_pos u).ne'
  have hfirst : Real.cosh x ^ 2 - Real.cos y ^ 2 = Real.cosh x ^ 2 / Real.cosh u ^ 2 := by
    apply (eq_div_iff hu).2
    rw [Real.sinh_sq] at hf
    linear_combination -hf
  have hsecond : Real.cosh u ^ 2 - Real.cos v ^ 2 = Real.cosh u ^ 2 / Real.cosh x ^ 2 := by
    apply (eq_div_iff hx).2
    rw [Real.sinh_sq] at hg
    linear_combination -hg
  apply (sq_eq_sq₀ (norm_nonneg (p K)) zero_le_one).mp
  rw [norm_p_sq]
  change (Real.cosh x ^ 2 - Real.cos y ^ 2) * (Real.cosh u ^ 2 - Real.cos v ^ 2) = 1 ^ 2
  rw [hfirst,hsecond]
  field_simp

theorem collinear_spectral_line {r : ℝ} (hr : 0 < r) {t : ℂ} (hx : t.re ≠ 0)
    (hcol : (Frontier.ratioB (slice r t)).im = 0) (ht : t ∈ locus r) :
    S (slice r t) ≠ 0 ∧ T (slice r t) ≠ 0 ∧ F₁ (slice r t) = 0 ∧ F₂ (slice r t) = 0 ∧
    ‖p (slice r t)‖ = 1 ∧ |t.re| = |signedP r t.im| ∧ contact r t.im = 0 := by
  have hz : (z (slice r t)).re ≠ 0 := by simpa using hx
  have hw : (w (slice r t)).re ≠ 0 := by simpa using mul_ne_zero hr.ne' hx
  obtain ⟨hf,hg⟩ := collinear_both_edges hz hw hcol ht
  obtain ⟨hp,hq⟩ := actual_slice_factors hr t
  have he := (hp.mp hf).symm.trans (hq.mp hg)
  have he' := congrArg (fun v : ℝ => v^2) he
  simp only [sq_abs] at he'
  exact ⟨nonzero_amplitude hz, nonzero_amplitude hw,hf,hg,double_edge_unit_norm hf hg,hp.mp hf,
    sub_eq_zero.mpr he'⟩

theorem collinear_spectral_line_locally_finite {r : ℝ} (hr : 0 < r) (hne : r ≠ 1) (t : ℂ) :
    ∃ V ∈ 𝓝 t, (V ∩ {z | z.re ≠ 0 ∧ z ∈ locus r ∧ (Frontier.ratioB (slice r z)).im = 0}).Finite := by
  obtain ⟨Y,hY,hfin⟩ := locally_finite_contact_heights hr hne t.im
  let graph (s : ℝ) (v : ℝ) : ℂ := ⟨s*signedP r v,v⟩
  refine ⟨Complex.im ⁻¹' Y,Complex.continuous_im.continuousAt.preimage_mem_nhds hY,?_⟩
  apply ((hfin.image (graph 1)).union (hfin.image (graph (-1)))).subset
  rintro z ⟨hy,hx,hz,hcol⟩
  obtain ⟨_,_,_,_,_,habs,hcontact⟩ := collinear_spectral_line hr hx hcol hz
  have hmem : z.im ∈ Y ∩ {v | contact r v = 0} := ⟨hy,hcontact⟩
  rcases abs_eq_abs.mp habs with hpos | hneg
  · exact Or.inl ⟨z.im,hmem,Complex.ext (by simpa [graph] using hpos.symm) rfl⟩
  · exact Or.inr ⟨z.im,hmem,Complex.ext (by simpa [graph] using hneg.symm) rfl⟩

end LinIsing.UISDC.SliceSpectrum
