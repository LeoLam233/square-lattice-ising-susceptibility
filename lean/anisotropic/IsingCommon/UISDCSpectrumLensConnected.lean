import IsingCommon.UISDCSpectrumSet
import Mathlib.Analysis.Convex.PathConnected

open Set
open scoped Topology

namespace LinIsing.UISDC.SpectralLens

open Targets Profiles

private theorem physical_strips {r y : ℝ} (hr : 0 < r)
    (hy : |y| ≤ Real.pi / (2 * max 1 r)) :
    |y| ≤ Real.pi / 2 ∧ |r * y| ≤ Real.pi / 2 := by
  let M := max 1 r
  have hm1 : 1 ≤ M := le_max_left _ _
  have hmr : r ≤ M := le_max_right _ _
  have hmp : 0 < M := lt_of_lt_of_le zero_lt_one hm1
  have hH : 0 ≤ Real.pi / (2 * M) := by positivity
  have hmH : M * (Real.pi / (2 * M)) = Real.pi / 2 := by
    field_simp [hmp.ne']
  constructor
  · exact hy.trans (div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num)
      (show 2 ≤ 2 * M by linarith))
  · rw [abs_mul, abs_of_pos hr]
    exact (mul_le_mul_of_nonneg_left hy hr.le).trans
      ((mul_le_mul_of_nonneg_right hmr hH).trans hmH.le)

private theorem abs_shrink {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (y : ℝ) :
    |c * y| ≤ |y| := by
  rw [abs_mul, abs_of_nonneg hc0]
  exact mul_le_of_le_one_left (abs_nonneg _) hc1

private theorem cos_shrink {c y : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hy : |y| ≤ Real.pi / 2) :
    Real.cos y ≤ Real.cos (c * y) := by
  rw [← Real.cos_abs y, ← Real.cos_abs (c * y)]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos])
    (abs_shrink hc0 hc1 y)

private theorem inverse_monotone {f : ℝ → ℝ} (hm : StrictMono f) (hs : Function.Surjective f) :
    Monotone (Function.invFun f) := by
  intro x y hxy
  apply hm.le_iff_le.mp
  rwa [Function.rightInverse_invFun hs x, Function.rightInverse_invFun hs y]

/-- The actual high-temperature lens contracts radially to the origin. -/
theorem high_star {r : ℝ} (hr : 0 < r) : StarConvex ℝ (0 : ℂ) (sliceRegion .high r) := by
  apply starConvex_zero_iff.mpr
  intro z hz c hc0 hc1
  change |z.im| < Real.pi / (2 * max 1 r) ∧
    |z.re| < min (Function.invFun (profileP r) (Real.cos z.im))
      (Function.invFun (profileQ r) (Real.cos (r * z.im))) at hz
  change |(c • z).im| < Real.pi / (2 * max 1 r) ∧
    |(c • z).re| < min (Function.invFun (profileP r) (Real.cos (c • z).im))
      (Function.invFun (profileQ r) (Real.cos (r * (c • z).im)))
  simp only [Complex.smul_re, Complex.smul_im, smul_eq_mul]
  obtain ⟨h₁, h₂⟩ := physical_strips hr hz.1.le
  have hP := profileP_bijection hr
  have hQ := profileQ_bijection hr
  refine ⟨(abs_shrink hc0 hc1 z.im).trans_lt hz.1, lt_min ?_ ?_⟩
  · exact ((abs_shrink hc0 hc1 z.re).trans_lt (lt_min_iff.mp hz.2).1).trans_le
      (inverse_monotone hP.1 hP.2 (cos_shrink hc0 hc1 h₁))
  · rw [show r * (c * z.im) = c * (r * z.im) by ring]
    exact ((abs_shrink hc0 hc1 z.re).trans_lt (lt_min_iff.mp hz.2).2).trans_le
      (inverse_monotone hQ.1 hQ.2 (cos_shrink hc0 hc1 h₂))

theorem high_closure_preconnected {r : ℝ} (hr : 0 < r) :
    IsPreconnected (closure (sliceRegion .high r)) := by
  apply IsPreconnected.closure
  by_cases h : (sliceRegion .high r).Nonempty
  · have hs := high_star hr
    exact (hs.isPathConnected (hs.mem h)).isConnected.isPreconnected
  · rw [Set.not_nonempty_iff_eq_empty.mp h]
    exact isPreconnected_empty

theorem high_closure_strips {r : ℝ} (hr : 0 < r) {z : ℂ} (hz : z ∈ closure (sliceRegion .high r)) :
    |z.im| ≤ Real.pi / 2 ∧ |r * z.im| ≤ Real.pi / 2 := by
  apply physical_strips hr
  have hclosed : IsClosed {w : ℂ | |w.im| ≤ Real.pi / (2 * max 1 r)} :=
    isClosed_le Complex.continuous_im.abs continuous_const
  exact closure_minimal (fun w hw => (show |w.im| < Real.pi / (2 * max 1 r) from hw.1).le)
    hclosed hz

end LinIsing.UISDC.SpectralLens
