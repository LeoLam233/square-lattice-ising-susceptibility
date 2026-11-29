import IsingCommon.UISDCSpectrumGlobalAxis
import IsingCommon.UISDCSpectrumLensConnected
import IsingCommon.UISDCLineEdgeChart
import IsingCommon.UISDCPhysicalPathContinuation
import IsingCommon.UISDCLocalModelIntegerPowers
import Mathlib.Analysis.RCLike.Sqrt

/-! UISDC 813–821. The positive real seed singles out the principal branch
of the square root of the true transfer ratio, in either axis orientation. -/
noncomputable section
namespace LinIsing.UISDC.SpectralLens
open Set Filter Lines Targets
open scoped Topology ComplexConjugate

def physicalAxisRoot (r : ℝ) (sw : Bool) := normalizedAxisRoot (firstScale r sw) (secondScale r sw)

def physicalAxisRatio (r : ℝ) (sw : Bool) := normalizedAxisRatio (firstScale r sw) (secondScale r sw)

private theorem physicalAxisRatio_eq {r : ℝ} (sw : Bool) {t : ℂ} (ht : t ≠ 0) :
    physicalAxisRatio r sw t = edgeB sw (slice r t) := by
  have htfr : transfer sw (slice r t) = orientedLine r sw t := by cases sw <;> rfl
  simp [physicalAxisRatio, normalizedAxisRatio, ht, axisRatio, edgeB, htfr, S, T,
    (oriented_axes r sw t).1,(oriented_axes r sw t).2]

private theorem axis_scales_pos {r : ℝ} (hr : 0 < r) (sw : Bool) :
    0 < firstScale r sw ∧ 0 < secondScale r sw := by cases sw <;> simp [firstScale,secondScale,hr]

theorem physical_principal_root {r : ℝ} (hr : 0 < r) (sw : Bool) :
    (∀ t ∈ closure (sliceRegion .high r), AnalyticAt ℂ (physicalAxisRoot r sw) t ∧
      0 < (physicalAxisRoot r sw t).re ∧ physicalAxisRoot r sw t ^ 2 = physicalAxisRatio r sw t) ∧
    (∀ x : ℝ, 0 < x → physicalAxisRoot r sw x =
      (Real.sqrt (Real.sinh (secondScale r sw * x) / Real.sinh (firstScale r sw * x)) : ℂ)) ∧
    (∀ t ∈ closure (sliceRegion .high r), t ≠ 0 → physicalAxisRatio r sw t = edgeB sw (slice r t)) ∧
    (∀ (g : ℂ → ℂ), ContinuousOn g (closure (sliceRegion .high r)) →
      (∀ t ∈ closure (sliceRegion .high r), g t^2 = physicalAxisRatio r sw t) →
      ∀ x ∈ closure (sliceRegion .high r), 0 < (g x).re →
        EqOn g (physicalAxisRoot r sw) (closure (sliceRegion .high r))) := by
  obtain ⟨hc,hd⟩ := axis_scales_pos hr sw
  have hstrip : ∀ t ∈ closure (sliceRegion .high r), |firstScale r sw * t.im| ≤ Real.pi / 2 ∧
      |secondScale r sw * t.im| ≤ Real.pi / 2 := by
    intro t ht
    obtain ⟨h₁,h₂⟩ := high_closure_strips hr ht
    cases sw
    · change |1 * t.im| ≤ Real.pi / 2 ∧ |r * t.im| ≤ Real.pi / 2
      rw [one_mul]
      exact ⟨h₁,h₂⟩
    · change |r * t.im| ≤ Real.pi / 2 ∧ |1 * t.im| ≤ Real.pi / 2
      rw [one_mul]
      exact ⟨h₂,h₁⟩
  obtain ⟨hbranch,hseed,hunique⟩ := global_axis_root hc hd hstrip
  exact ⟨hbranch,hseed,fun _ _ ht => physicalAxisRatio_eq sw ht,hunique (high_closure_preconnected hr)⟩

theorem product_real_pos_on_lens {r : ℝ} (hr : 0 < r) {t : ℂ}
    (ht : t ∈ closure (sliceRegion .high r)) (hz : t ≠ 0) :
    0 < (T (slice r t) * conj (S (slice r t))).re := by
  obtain ⟨h₁,h₂⟩ := high_closure_strips hr ht
  simpa [S,T] using sinh_product_real_pos hr hz h₁ h₂

private theorem joint_high_closure_on_line {r : ℝ} (hr : 0 < r) {t : ℂ}
    (h : slice r t ∈ closure domainH) : t ∈ closure (sliceRegion .high r) := by
  let f : ℝ → ℂ := fun u => (1-u) • t
  have hm : MapsTo f (Ioo 0 1) (sliceRegion .high r) := by
    intro u hu
    rw [← Profiles.exact_pullbacks hr]
    change slice r ((1-u) • t) ∈ domainH
    rw [(slice_real_linear r).map_smul]
    exact Components.joint_high_inward h hu
  have h₀ : (0 : ℝ) ∈ closure (Ioo (0:ℝ) 1) := by rw [closure_Ioo (by norm_num : (0:ℝ) ≠ 1)]; simp
  have hf : Continuous f := by dsimp [f]; fun_prop
  simpa [f] using hm.closure hf h₀

theorem negative_regular_principal_root {r : ℝ} (hr : 0 < r) (sw : Bool) {t : ℂ}
    (hface : slice r t ∈ regularFace .high sw true) :
    t ∈ closure (sliceRegion .high r) ∧ 0 < (T (slice r t) * conj (S (slice r t))).re ∧
      AnalyticAt ℂ (physicalAxisRoot r sw) t ∧ 0 < (physicalAxisRoot r sw t).re ∧
      physicalAxisRoot r sw t ^ 2 = edgeB sw (slice r t) ∧
      physicalAxisRoot r sw t = principalHalf (edgeB sw (slice r t)) := by
  have h := hface.1
  have hcl := joint_high_closure_on_line hr (frontier_subset_closure h)
  have hz : t ≠ 0 := by
    rintro rfl
    have hs := hface.2.1
    cases sw <;> simp [transfer,slice,S,z] at hs
  obtain ⟨hall,_,_,_⟩ := physical_principal_root hr sw
  obtain ⟨hA,hpos,hsq⟩ := hall t hcl
  have he := physicalAxisRatio_eq (r := r) sw hz
  exact ⟨hcl,product_real_pos_on_lens hr hcl hz,hA,hpos,hsq.trans he,congrArg principalHalf he⟩

/-- The physical lift is exactly the standard complex principal square root
and the zero logarithm sheet of the angular coefficient at the chosen face. -/
theorem negative_regular_physical_sheet {r : ℝ} (hr : 0 < r) (sw : Bool) {t : ℂ}
    (hface : slice r t ∈ regularFace .high sw true) :
    physicalAxisRoot r sw t = Complex.sqrt (edgeB sw (slice r t)) ∧
      Negative.chartRoot 0 (edgeB sw (slice r t)) = physicalAxisRoot r sw t := by
  obtain ⟨_,_,_,_,_,hpr⟩ := negative_regular_principal_root hr sw hface
  have hB : edgeB sw (slice r t) ≠ 0 := div_ne_zero hface.2.2.1 hface.2.1
  have hroot (z : ℂ) : principalHalf z = Complex.sqrt z := by
    simp only [principalHalf, Complex.sqrt, one_div]
  rw [hpr,hroot,sqrt_eq_exp hB]
  exact ⟨rfl,by simp [Negative.chartRoot, Negative.chosenLog]⟩

end LinIsing.UISDC.SpectralLens
