import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Tactic.LinearCombination

/-! Morera across a real segment. Cut every crossing rectangle at height
zero; the two new horizontal edges cancel and the vertical integrals
add back on their actual intervals. This supplies the analytic gluing
step of Schwarz reflection. -/
namespace LinIsing.ISO
noncomputable section
open Set Filter Complex Metric MeasureTheory
open scoped Topology Interval

def rectangularPeriod (f : ℂ → ℂ) (a b c d : ℝ) : ℂ :=
  (∫ t in a..b,f ((t:ℂ)+(c:ℂ)*I))-(∫ t in a..b,f ((t:ℂ)+(d:ℂ)*I))+
    I • (∫ t in c..d,f ((b:ℂ)+(t:ℂ)*I))-I • (∫ t in c..d,f ((a:ℂ)+(t:ℂ)*I))

theorem one_side_period_zero {U : Set ℂ} {f : ℂ → ℂ} (hc : ContinuousOn f U)
    (hd : ∀ z∈U,z.im≠0 → DifferentiableAt ℂ f z) (a b c d : ℝ)
    (hr : uIcc a b ×ℂ uIcc c d ⊆ U) (h0 : 0∉Ioo (min c d) (max c d)) : rectangularPeriod f a b c d=0 := by
  let z := (a:ℂ)+(c:ℂ)*I
  let w := (b:ℂ)+(d:ℂ)*I
  have hre : z.re=a := by simp [z,Complex.mul_re]
  have hrw : w.re=b := by simp [w,Complex.mul_re]
  have hie : z.im=c := by simp [z,Complex.mul_im]
  have hiw : w.im=d := by simp [w,Complex.mul_im]
  have hrect : ContinuousOn f (uIcc z.re w.re ×ℂ uIcc z.im w.im) := by rw [hre,hrw,hie,hiw]; exact hc.mono hr
  have hdiff : DifferentiableOn ℂ f (Ioo (min z.re w.re) (max z.re w.re) ×ℂ Ioo (min z.im w.im) (max z.im w.im)) := by
    rw [hre,hrw,hie,hiw]
    intro v hv
    exact (hd v (hr ⟨⟨hv.1.1.le,hv.1.2.le⟩,⟨hv.2.1.le,hv.2.2.le⟩⟩) (fun h => h0 (h ▸ hv.2))).differentiableWithinAt
  simpa only [rectangularPeriod,hre,hrw,hie,hiw] using integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn f z w hrect hdiff

theorem zero_period_across_axis {U : Set ℂ} {f : ℂ → ℂ} (hc : ContinuousOn f U)
    (hd : ∀ z∈U,z.im≠0 → DifferentiableAt ℂ f z) (a b c d : ℝ)
    (hr : uIcc a b ×ℂ uIcc c d⊆U) : rectangularPeriod f a b c d=0 := by
  by_cases h0 : 0∈Ioo (min c d) (max c d)
  · have hz : 0∈uIcc c d := ⟨h0.1.le,h0.2.le⟩
    have hL : uIcc c 0⊆uIcc c d := uIcc_subset_uIcc left_mem_uIcc hz
    have hR : uIcc 0 d⊆uIcc c d := uIcc_subset_uIcc hz right_mem_uIcc
    have hL0 : 0∉Ioo (min c 0) (max c 0) := by rcases le_total c 0 with h|h <;> simp [h]
    have hR0 : 0∉Ioo (min 0 d) (max 0 d) := by rcases le_total 0 d with h|h <;> simp [h]
    have hl := one_side_period_zero hc hd a b c 0 (fun _ h => hr ⟨h.1,hL h.2⟩) hL0
    have hh := one_side_period_zero hc hd a b 0 d (fun _ h => hr ⟨h.1,hR h.2⟩) hR0
    have hI (x : ℝ) (hx : x∈uIcc a b) : (∫ t in c..0,f ((x:ℂ)+(t:ℂ)*I))+
        (∫ t in 0..d,f ((x:ℂ)+(t:ℂ)*I))=∫ t in c..d,f ((x:ℂ)+(t:ℂ)*I) := by
      have hm : ContinuousOn (fun t : ℝ => f ((x:ℂ)+(t:ℂ)*I)) (uIcc c d) := by
        apply hc.comp (by fun_prop)
        intro t ht
        apply hr
        simpa only [mem_reProdIm,Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,mul_zero,mul_one,zero_mul,sub_zero,add_zero,zero_add] using And.intro hx ht
      exact intervalIntegral.integral_add_adjacent_intervals (hm.mono hL).intervalIntegrable (hm.mono hR).intervalIntegrable
    unfold rectangularPeriod at hl hh ⊢
    rw [←hI b right_mem_uIcc,←hI a left_mem_uIcc,smul_add,smul_add]
    linear_combination hl+hh
  · exact one_side_period_zero hc hd a b c d hr h0

theorem analytic_glue_real_axis {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ} (hc : ContinuousOn f U)
    (hd : ∀ z∈U,z.im≠0 → DifferentiableAt ℂ f z) : AnalyticOnNhd ℂ f U := by
  have hcons : Complex.IsConservativeOn f U := by
    intro z w hz
    apply eq_neg_of_add_eq_zero_left
    rw [Complex.wedgeIntegral_add_wedgeIntegral_eq]
    exact zero_period_across_axis hc hd z.re w.re z.im w.im hz
  exact ((Complex.isConservativeOn_and_continuousOn_iff_isDifferentiableOn hU).mp ⟨hcons,hc⟩).analyticOnNhd hU

end
end LinIsing.ISO
