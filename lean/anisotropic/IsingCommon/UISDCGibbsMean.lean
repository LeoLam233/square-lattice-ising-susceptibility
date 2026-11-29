import IsingCommon.UISDCGibbsTranslation
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! Translation-invariant order parameter of the actual homogeneous
measure, its second moment and the conditional one-site expectation. -/
noncomputable section
namespace LinIsing.UISDC.Gibbs
open Set Filter MeasureTheory BoundaryJets.Physical
open scoped Topology BigOperators

def magnetizationVector {μ : Measure External.Configuration} [IsProbabilityMeasure μ] (hμ : invariantLaw μ) :
    SpinHilbert μ :=
  (shiftAction hμ true).projection ((shiftAction hμ false).projection (spinVector μ 0))

theorem physical_projection {μ : Measure External.Configuration} [IsProbabilityMeasure μ] (hμ : invariantLaw μ) :
    Tendsto (boxVector μ) atTop (𝓝 (magnetizationVector hμ)) ∧
    (∀ v,translation hμ v (magnetizationVector hμ)=magnetizationVector hμ) ∧
    (∀ f : SpinHilbert μ,(∀ v,translation hμ v f=f) →
      ∀ v,inner ℝ (magnetizationVector hμ) f=inner ℝ (spinVector μ v) f) := by
  obtain ⟨hlim,hx,hy,hproj⟩ := IntegerShift.square_projection (shiftAction hμ true) (shiftAction hμ false)
    (actions_commute hμ) (spinVector μ 0)
  refine ⟨?_,?_,?_⟩
  · simpa only [box_as_average,magnetizationVector] using hlim
  · intro v
    have he : v=(v.1,0)+(0,v.2) := by ext <;> simp
    calc translation hμ v (magnetizationVector hμ) =
        translation hμ (v.1,0) (translation hμ (0,v.2) (magnetizationVector hμ)) := by
          conv_lhs => rw [he,translation_add]
      _ = _ := by
        have h₁ : translation hμ (v.1,0) (magnetizationVector hμ)=magnetizationVector hμ := hx _
        have h₂ : translation hμ (0,v.2) (magnetizationVector hμ)=magnetizationVector hμ := hy _
        rw [h₂,h₁]
  · intro f hfix v
    have h₀ : inner ℝ (magnetizationVector hμ) f=inner ℝ (spinVector μ 0) f :=
      hproj f (hfix (1,0)) (hfix (0,1))
    rw [h₀]
    calc _=inner ℝ (translation hμ v (spinVector μ 0)) (translation hμ v f) :=
            ((translation hμ v).inner_map_map _ _).symm
         _=_ := by rw [translate_spin,zero_add,hfix]

theorem spin_box_inner (μ : Measure External.Configuration) [IsProbabilityMeasure μ] (L : ℕ) :
    inner ℝ (spinVector μ 0) (boxVector μ L)=∫ σ,External.spin σ 0*boxAverage L σ ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(spin_mem μ 0).coeFn_toLp,box_vector_ae μ L] with σ hs hb
  change inner ℝ ((spinVector μ 0) σ) ((boxVector μ L) σ)=_
  rw [show (spinVector μ 0) σ=External.spin σ 0 from hs,hb,Real.inner_apply,mul_comm]

theorem represented_second_moment {μ : Measure External.Configuration} [IsProbabilityMeasure μ]
    (hμ : invariantLaw μ) {M₂ : ℝ}
    (hM : Tendsto (fun L => ∫ σ,External.spin σ 0*boxAverage L σ ∂μ) atTop (𝓝 M₂)) :
    (∫ σ,(magnetizationVector hμ σ)^2 ∂μ)=M₂ ∧
    (∫ σ,External.spin σ 0*magnetizationVector hμ σ ∂μ)=M₂ := by
  obtain ⟨hlim,hinv,horth⟩ := physical_projection hμ
  let m := magnetizationVector hμ
  have hs : inner ℝ (spinVector μ 0) m=M₂ := by
    apply tendsto_nhds_unique (tendsto_const_nhds.inner hlim)
    simpa only [spin_box_inner] using hM
  have he : inner ℝ m m=M₂ := (horth m hinv 0).trans hs
  constructor
  · simpa only [L2.inner_def,Real.inner_apply,pow_two] using he
  · rw [←hs,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(spin_mem μ 0).coeFn_toLp] with σ hl
    change _=inner ℝ ((spinVector μ 0) σ) (m σ)
    rw [show (spinVector μ 0) σ=External.spin σ 0 from hl,Real.inner_apply,mul_comm]

theorem representative_subsequence {μ : Measure External.Configuration} [IsProbabilityMeasure μ] (hμ : invariantLaw μ) :
    ∃ s : ℕ→ℕ,StrictMono s ∧ ∀ᵐ σ ∂μ,Tendsto (fun k => boxAverage (s k) σ) atTop (𝓝 (magnetizationVector hμ σ)) := by
  obtain ⟨s,hs,h⟩ := (tendstoInMeasure_of_tendsto_Lp (physical_projection hμ).1).exists_seq_tendsto_ae
  refine ⟨s,hs,?_⟩
  filter_upwards [h,ae_all_iff.mpr (fun k => box_vector_ae μ (s k))] with σ hl he
  exact hl.congr (fun k => he k)

end LinIsing.UISDC.Gibbs
