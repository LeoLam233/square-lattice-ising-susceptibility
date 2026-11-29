import IsingCommon.UISDCGibbsTail

/-! Test the physical projection on Borel magnetization events, then condition
the genuine DLR probability on each such positive-probability event. -/
noncomputable section
namespace LinIsing.UISDC.Gibbs
open Set Filter MeasureTheory BoundaryJets.Physical
open scoped Topology BigOperators

theorem representative_invariant {μ : Measure External.Configuration} [IsProbabilityMeasure μ]
    (hμ : invariantLaw μ) {m : External.Configuration→ℝ} (hm : m=ᵐ[μ] magnetizationVector hμ)
    (v : LatticeSite) : (fun σ => m (latticeShift v σ))=ᵐ[μ] m := by
  have h := Lp.coeFn_compMeasurePreserving (magnetizationVector hμ) (hμ v)
  change (translation hμ v (magnetizationVector hμ) : External.Configuration→ℝ)=ᵐ[μ] _ at h
  rw [(physical_projection hμ).2.1 v] at h
  exact EventuallyEq.trans ((hμ v).quasiMeasurePreserving.ae hm) (h.symm.trans hm.symm)

theorem indicator_fixed {μ : Measure External.Configuration} [IsProbabilityMeasure μ] (hμ : invariantLaw μ)
    {E : Set External.Configuration} (hE : MeasurableSet E)
    (h : ∀ v,(latticeShift v ⁻¹' E)=ᵐ[μ] E) (v : LatticeSite) :
    translation hμ v (indicatorConstLp 2 hE (measure_ne_top μ E) (1:ℝ)) =
      indicatorConstLp 2 hE (measure_ne_top μ E) (1:ℝ) := by
  classical
  let w : SpinHilbert μ := indicatorConstLp 2 hE (measure_ne_top μ E) (1:ℝ)
  have hw : (w : External.Configuration→ℝ)=ᵐ[μ] E.indicator (fun _ => 1) := indicatorConstLp_coeFn
  apply Lp.ext
  refine (Lp.coeFn_compMeasurePreserving w (hμ v)).trans ?_
  refine EventuallyEq.trans ((hμ v).quasiMeasurePreserving.ae hw) ?_
  refine EventuallyEq.trans ?_ hw.symm
  filter_upwards [h v] with σ hs
  have hh : latticeShift v σ∈E ↔ σ∈E := Iff.of_eq hs
  by_cases hv : σ∈E
  · simp [hv,hh.mpr hv]
  · have hno : latticeShift v σ ∉ E := fun hn => hv (hh.mp hn)
    simp [hv,hno]

/-- The test-set characterization of E[σ_v | m]=m for every site. -/
theorem physical_conditional_spin {μ : Measure External.Configuration} [IsProbabilityMeasure μ]
    (hμ : invariantLaw μ) {m : External.Configuration→ℝ} (hmB : Measurable m)
    (hm : m=ᵐ[μ] magnetizationVector hμ) {S : Set ℝ} (hS : MeasurableSet S) (v : LatticeSite) :
    (∫ σ in m ⁻¹' S,External.spin σ v ∂μ)=∫ σ in m ⁻¹' S,m σ ∂μ := by
  let E := m ⁻¹' S
  have hE : MeasurableSet E := hmB hS
  have hsame (j : LatticeSite) : (latticeShift j ⁻¹' E)=ᵐ[μ] E := by
    filter_upwards [representative_invariant hμ hm j] with σ hs
    change (m (latticeShift j σ)∈S)=(m σ∈S)
    rw [hs]
  let w : SpinHilbert μ := indicatorConstLp 2 hE (measure_ne_top μ E) (1:ℝ)
  have hp := (physical_projection hμ).2.2 w (indicator_fixed hμ hE hsame) v
  rw [real_inner_comm w (magnetizationVector hμ),real_inner_comm w (spinVector μ v)] at hp
  change inner ℝ (indicatorConstLp 2 hE (measure_ne_top μ E) (1:ℝ)) _=inner ℝ (indicatorConstLp 2 hE (measure_ne_top μ E) (1:ℝ)) _ at hp
  rw [L2.inner_indicatorConstLp_one,L2.inner_indicatorConstLp_one] at hp
  exact (integral_congr_ae (ae_restrict_of_ae (spin_mem μ v).coeFn_toLp.symm)).trans
    (hp.symm.trans (integral_congr_ae (ae_restrict_of_ae hm.symm)))

def conditioned (μ : Measure External.Configuration) (E : Set External.Configuration) :=
  (μ E)⁻¹ • μ.restrict E

theorem conditioned_probability {μ : Measure External.Configuration} [IsProbabilityMeasure μ]
    {E : Set External.Configuration} (hp : μ E ≠ 0) : IsProbabilityMeasure (conditioned μ E) := by
  constructor
  simp [conditioned,ENNReal.inv_mul_cancel hp (measure_ne_top μ E)]

/-- A Borel event of the tail representative preserves every finite-volume
specification, including translations and the original exterior tests. -/
theorem conditioned_gibbs {x y : ℝ} {μ : Measure External.Configuration}
    (hg : External.homogeneousGibbs x y μ) {m : External.Configuration→ℝ}
    (hmB : Measurable m) (hfix : ∀ v,(fun σ => m (latticeShift v σ))=ᵐ[μ] m)
    (ht : ∀ (V : Finset LatticeSite) (σ ξ : External.Configuration),(∀ i∉V,σ i=ξ i) → m σ=m ξ)
    {S : Set ℝ} (hS : MeasurableSet S) (hp : μ (m ⁻¹' S) ≠ 0) :
    External.homogeneousGibbs x y (conditioned μ (m ⁻¹' S)) := by
  let _ := hg.1
  let E := m ⁻¹' S
  have hE : MeasurableSet E := hmB hS
  refine ⟨conditioned_probability hp,?_,?_⟩
  · intro v
    have hsame : (latticeShift v ⁻¹' E)=ᵐ[μ] E := by
      filter_upwards [hfix v] with σ hh
      change (m (latticeShift v σ)∈S)=(m σ∈S)
      rw [hh]
    have h := (hg.2.1 v).restrict_preimage hE
    change MeasurePreserving (latticeShift v) (μ.restrict (latticeShift v ⁻¹' E)) (μ.restrict E) at h
    rw [Measure.restrict_congr_set hsame] at h
    exact h.smul_measure _
  · intro V η F hF hf
    have hout : ∀ σ∈F∩E,∀ ξ,(∀ i∉V,σ i=ξ i) → ξ∈F∩E := by
      intro σ hs ξ hσ
      exact ⟨hf σ hs.1 ξ hσ,show m ξ∈S from ht V σ ξ hσ ▸ hs.2⟩
    have h := hg.2.2 V η (F∩E) (hF.inter hE) hout
    simp only [conditioned,Measure.restrict_smul,Measure.restrict_restrict hF,integral_smul_measure]
    exact congrArg _ h

end LinIsing.UISDC.Gibbs
