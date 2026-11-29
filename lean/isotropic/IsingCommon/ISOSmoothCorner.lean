import IsingCommon.ISOConstrainedPeriod
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! Smooth the two corners of the actual piecewise profile. The scalar
regularization is exactly the original positive part outside its shrinking
transition interval and its derivative has a uniform bound there as well. -/
namespace LinIsing.ISO
noncomputable section
open Set Filter Metric
open scoped Topology

def smoothPositive (δ r : ℝ) : ℝ := r*Real.smoothTransition ((r+δ)/(2*δ))

theorem smoothPositive_smooth (δ : ℝ) : ContDiff ℝ 2 (smoothPositive δ) := by
  unfold smoothPositive
  exact contDiff_id.mul (Real.smoothTransition.contDiff.comp ((contDiff_id.add contDiff_const).div_const _))

theorem smoothPositive_left {δ r : ℝ} (hδ : 0<δ) (hr : r≤ -δ) : smoothPositive δ r=0 := by
  have hs : (r+δ)/(2*δ)≤0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  simp [smoothPositive,Real.smoothTransition.zero_of_nonpos hs]

theorem smoothPositive_right {δ r : ℝ} (hδ : 0<δ) (hr : δ≤r) : smoothPositive δ r=r := by
  have hs : 1≤(r+δ)/(2*δ) := (one_le_div (by positivity)).mpr (by linarith)
  simp [smoothPositive,Real.smoothTransition.one_of_one_le hs]

theorem smoothPositive_exact {δ r : ℝ} (hδ : 0<δ) (hr : δ≤|r|) : smoothPositive δ r=max r 0 := by
  rcases le_or_gt 0 r with h|h
  · rw [abs_of_nonneg h] at hr; rw [max_eq_left h,smoothPositive_right hδ hr]
  · rw [abs_of_neg h] at hr; rw [max_eq_right h.le,smoothPositive_left hδ (by linarith)]

theorem smoothPositive_error {δ : ℝ} (hδ : 0<δ) (r : ℝ) : |smoothPositive δ r-max r 0|≤δ := by
  by_cases h : δ≤|r|
  · rw [smoothPositive_exact hδ h,sub_self,abs_zero]; exact hδ.le
  have hr := abs_lt.mp (lt_of_not_ge h)
  let τ := Real.smoothTransition ((r+δ)/(2*δ))
  have hτ : 0≤τ := Real.smoothTransition.nonneg _
  have h1 : τ≤1 := Real.smoothTransition.le_one _
  change |r*τ-max r 0|≤δ
  rcases le_or_gt 0 r with h|h
  · rw [max_eq_left h]; apply abs_le.mpr
    constructor <;> nlinarith [mul_nonneg h hτ,mul_le_mul_of_nonneg_left h1 h]
  · rw [max_eq_right h.le,sub_zero]; apply abs_le.mpr
    constructor <;> nlinarith [mul_nonpos_of_nonpos_of_nonneg h.le hτ,mul_le_mul_of_nonpos_left h1 h.le]

theorem smoothPositive_deriv {δ r : ℝ} :
    deriv (smoothPositive δ) r = Real.smoothTransition ((r+δ)/(2*δ))+
      (r/(2*δ))*deriv Real.smoothTransition ((r+δ)/(2*δ)) := by
  have hh : Differentiable ℝ Real.smoothTransition := (Real.smoothTransition.contDiff (n:=1)).differentiable (by norm_num)
  have hg := ((hasDerivAt_id r).add_const δ).div_const (2*δ)
  have h := (hasDerivAt_id r).mul ((hh ((r+δ)/(2*δ))).hasDerivAt.comp r hg)
  exact h.deriv.trans (by simp only [Function.comp_apply,id_eq]; ring)

theorem smoothPositive_uniform_deriv :
    ∃ M>0, ∀ δ>0, ∀ r : ℝ, |deriv (smoothPositive δ) r|≤M := by
  have hT : Continuous (deriv Real.smoothTransition) := (Real.smoothTransition.contDiff (n:=2)).continuous_deriv (by norm_num)
  obtain ⟨L,hL⟩ := (isCompact_Icc (a:=0) (b:=1)).bddAbove_image (f:=fun u => |deriv Real.smoothTransition u|) hT.abs.continuousOn
  let M := 1+max 0 L
  have h1 : 1≤M := le_add_of_nonneg_right (le_max_left _ _)
  refine ⟨M,zero_lt_one.trans_le h1,?_⟩
  intro δ hδ r
  rcases lt_or_ge r (-δ) with hr|hr
  · have he : smoothPositive δ =ᶠ[𝓝 r] (fun _ => 0) := (gt_mem_nhds hr).mono (fun _ h => smoothPositive_left hδ h.le)
    rw [he.deriv_eq,deriv_const,abs_zero]; exact zero_le_one.trans h1
  rcases lt_or_ge δ r with hr'|hr'
  · have he : smoothPositive δ =ᶠ[𝓝 r] id := (lt_mem_nhds hr').mono (fun _ h => smoothPositive_right hδ h.le)
    rw [he.deriv_eq,deriv_id,abs_one]; exact h1
  let u := (r+δ)/(2*δ)
  have hu : u∈Icc (0:ℝ) 1 := ⟨div_nonneg (by linarith) (by positivity),(div_le_one (by positivity)).mpr (by linarith)⟩
  have hrat : |r/(2*δ)|≤1 := by
    rw [abs_div,abs_of_pos (by positivity : 0<2*δ),div_le_one (by positivity)]
    exact (abs_le.mpr ⟨hr,hr'⟩).trans (by linarith)
  have hmul : |(r/(2*δ))*deriv Real.smoothTransition u|≤max 0 L := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right hrat (abs_nonneg _)).trans (by rw [one_mul]; exact (hL ⟨u,hu,rfl⟩).trans (le_max_right _ _))
  rw [smoothPositive_deriv]
  exact (abs_add_le _ _).trans (add_le_add (by rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]; exact Real.smoothTransition.le_one _) hmul)

end
end LinIsing.ISO
