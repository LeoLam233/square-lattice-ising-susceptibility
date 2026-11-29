import IsingCommon.UISDCSignFactors
import Mathlib.Analysis.SpecialFunctions.Arsinh

/-! Positive signs select the unique centered imaginary strips. Negative
signs select the independently reflected positive real quadrant. -/
noncomputable section
namespace LinIsing.UISDC.WholeSpectrum
open Set Real

def normalizedHigh (K : Coupling) : Coupling :=
  translated (-round ((z K).im/π)) (-round ((w K).im/π)) K

theorem shifted_imaginary (U : ℂ) : (U+(((-round (U.im/π):ℤ):ℝ)*π:ℝ)*Complex.I).im
    =U.im-nearestPeak U.im := by simp [nearestPeak];ring

theorem normalized_high {K : Coupling} (h₁ : 0<F₁ K) (h₂ : 0<F₂ K) : normalizedHigh K∈domainH := by
  have h1 := (factor_pos (z K).re (w K).re (z K).im).mp h₁
  have h2 := (factor_pos (w K).re (z K).re (w K).im).mp h₂
  have hz := (threshold_nonneg (z K).re (w K).re).trans_lt h1
  have hw := (threshold_nonneg (w K).re (z K).re).trans_lt h2
  change |(z (normalizedHigh K)).im|<π/2 ∧ |(w (normalizedHigh K)).im|<π/2 ∧ _ ∧ _
  simp only [normalizedHigh,z_translated,w_translated,shifted_imaginary]
  have re (U : ℂ) (a : ℝ) : (U+(a:ℂ)*Complex.I).re=U.re := by simp
  simp only [re,residual_cos]
  exact ⟨residual_interior (abs_pos.mp hz),residual_interior (abs_pos.mp hw),h1,h2⟩

def fold (t : ℂ) : ℂ := if t.re<0 then -t else t
def normalizedLow (K : Coupling) : Coupling := reflected (decide ((z K).re<0)) (decide ((w K).re<0)) K

theorem fold_re (t : ℂ) : (fold t).re=|t.re| := by
  by_cases h : t.re<0
  · simp [fold,h,abs_of_neg h]
  · simp [fold,h,abs_of_nonneg (le_of_not_gt h)]

theorem fold_cos (t : ℂ) : |cos (fold t).im|=|cos t.im| := by
  by_cases h : t.re<0 <;> simp [fold,h]

theorem normalized_low {K : Coupling} (h₁ : F₁ K<0) (h₂ : F₂ K<0) : normalizedLow K∈domainL := by
  have h1 := (factor_neg (z K).re (w K).re (z K).im).mp h₁
  have h2 := (factor_neg (w K).re (z K).re (w K).im).mp h₂
  have n₁ : (z K).re≠0 := by
    intro h
    simp [threshold,h] at h2
    exact (abs_nonneg _).not_gt h2
  have n₂ : (w K).re≠0 := by
    intro h
    simp [threshold,h] at h1
    exact (abs_nonneg _).not_gt h1
  have ze : z (normalizedLow K)=fold (z K) := by
    simp [normalizedLow,reflected,fold,z]
  have we : w (normalizedLow K)=fold (w K) := by
    simp [normalizedLow,reflected,fold,w]
  change 0<(z (normalizedLow K)).re ∧ 0<(w (normalizedLow K)).re ∧ _ ∧ _
  simp only [ze,we,fold_re,fold_cos,cosh_abs]
  exact ⟨abs_pos.mpr n₁,abs_pos.mpr n₂,h1,h2⟩

theorem phase_component_at (phase : Phase) {K : Coupling} (h : K∈phaseDomain phase) :
    phaseDomain phase=connectedComponentIn spectrumᶜ K := by
  have data : ∃ x y : ℝ,realPhase phase x y := by
    cases phase with
    | high =>
      refine ⟨arsinh (1/2)/2,arsinh (1/2)/2,?_⟩
      have hv := arsinh_pos_iff.mpr (show 0<(1/2:ℝ) by norm_num)
      simp only [realPhase,show 2*(arsinh (1/2)/2)=arsinh (1/2) by ring,sinh_arsinh]
      exact ⟨half_pos hv,half_pos hv,by norm_num,by norm_num⟩
    | low =>
      exact ⟨1,1,by constructor <;> norm_num [realPhase];nlinarith [self_le_sinh_iff.mpr (show (0:ℝ)≤2 by norm_num)]⟩
  obtain ⟨x,y,hp⟩ := data
  rw [Components.physical_component phase hp] at h ⊢
  exact connectedComponentIn_eq h

theorem spectrum_iff_nonpositive (K : Coupling) : K∈spectrum ↔ F₁ K*F₂ K≤0 := by
  refine ⟨?_,mixed_sign_spectral K⟩
  intro h
  apply le_of_not_gt
  intro hp
  rcases mul_pos_iff.mp hp with hs|hs
  · have hK := normalized_high hs.1 hs.2
    have hD := phase_component_at .high hK
    have hh : normalizedHigh K∈phaseDomain .high := hK
    rw [hD] at hh
    have hno := (connectedComponentIn_subset _ _) hh
    exact hno ((translated_spectrum _ _ K).mpr h)
  · have hK := normalized_low hs.1 hs.2
    have hD := phase_component_at .low hK
    have hh : normalizedLow K∈phaseDomain .low := hK
    rw [hD] at hh
    have hno := (connectedComponentIn_subset _ _) hh
    exact hno ((reflected_spectrum _ _ K).mpr h)

end LinIsing.UISDC.WholeSpectrum
