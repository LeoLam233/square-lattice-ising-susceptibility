import IsingCommon.UISDCEqualDisk
import IsingCommon.UISDCEqualCover

/-! Original equal-ratio disk and exterior coordinate lemma, conditions
and universal-cover/deck statements on the physical temperature domains. -/
noncomputable section
namespace LinIsing.UISDC.EqualRatio
open Set Targets

theorem manuscript_equal_cover :
    (∀ t, slice 1 t∈spectrum ↔ ‖Complex.sinh t‖=1) ∧
    (∀ t : ℂ,
      (t∈sliceRegion .high 1 ↔ |t.im|<Real.pi/2 ∧ |t.re|<Real.arsinh (Real.cos t.im)) ∧
      (t∈sliceRegion .low 1 ↔ Real.arsinh |Real.cos t.im|<t.re)) ∧
    Set.BijOn Complex.sinh (sliceRegion .high 1) disk ∧
    AnalyticOnNhd ℂ Complex.sinh (sliceRegion .high 1) ∧
    (∃ inv : ℂ→ℂ,AnalyticOnNhd ℂ inv disk ∧ Set.MapsTo inv disk (sliceRegion .high 1) ∧
      Set.LeftInvOn inv Complex.sinh (sliceRegion .high 1) ∧ Set.RightInvOn inv Complex.sinh disk) ∧
    ∃ cover : sliceRegion .low 1 → exterior,
      (∀ t,(cover t:ℂ)=Complex.sinh (t:ℂ)) ∧ IsCoveringMap cover ∧ Function.Surjective cover ∧
      IsSimplyConnected (sliceRegion .low 1) ∧
      (∀ k : ℤ,∃ e : (sliceRegion .low 1) ≃ₜ (sliceRegion .low 1),
        (∀ t,(e t:ℂ)=shift k (t:ℂ)) ∧ cover ∘ e=cover) ∧
      (∀ e : (sliceRegion .low 1) ≃ₜ (sliceRegion .low 1),
        cover ∘ e=cover → ∃ k : ℤ,∀ t,(e t:ℂ)=shift k (t:ℂ)) := by
  obtain ⟨hB,hA,hI⟩ := high_biholomorphism
  exact ⟨diagonal_spectrum_iff,equal_regions,hB,hA,hI,lowCover,fun _=>rfl,physical_equal_universal_cover⟩

end LinIsing.UISDC.EqualRatio
