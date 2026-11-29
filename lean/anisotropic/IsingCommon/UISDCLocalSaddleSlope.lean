import IsingCommon.UISDCLocalResonantOrder
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! The decreasing real-particle slope used at 2604–2611,
with a uniform logarithmic gradient on the full middle range. -/
namespace LinIsing.UISDC.Negative
noncomputable section
open Set Filter
open scoped Topology

def realSlope (c j x : ℝ) : ℝ := 2*j/x-x*Real.log (j-(x^2-1)/2)+2*c*x

def particleGradient (c j x : ℝ) : ℝ :=
  -2*j/x^2-Real.log (j-(x^2-1)/2)+x^2/(j-(x^2-1)/2)+2*c

theorem realSlope_nat (c j : ℝ) (n : ℕ) : realSlope c j n=slope c n j := rfl

theorem realSlope_hasDerivAt (c j x : ℝ) (hx : x≠0) (hy : j-(x^2-1)/2≠0) :
    HasDerivAt (realSlope c j) (particleGradient c j x) x :=
  BoundaryJets.NegativeEdge.hasDerivAt_manuscriptSaddle_particle c x j hx hy

theorem uniform_particle_gradient {c j x : ℝ} (hj : 0<j)
    (hxj : x^2≤j) (hlog : 2*(Real.log 2+2+2*c)≤Real.log j) :
    particleGradient c j x≤ -Real.log j/2 := by
  let y := j-(x^2-1)/2
  have hyl : j/2≤y := by dsimp only [y];linarith
  have hy : 0<y := (half_pos hj).trans_le hyl
  have hh := Real.log_le_log (half_pos hj) hyl
  rw [Real.log_div hj.ne' (by norm_num : (2:ℝ)≠0)] at hh
  have hrat : x^2/y≤2 := (div_le_iff₀ hy).mpr (by linarith)
  have hneg : -2*j/x^2≤0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
  change -2*j/x^2-Real.log y+x^2/y+2*c≤_
  linarith

/-- Finite difference bound for any two real particle locations in
the same middle window (the application has squared locations O(j/log j)). -/
theorem realSlope_interval {c j a b : ℝ} (hj : 0<j) (ha : 0<a) (hab : a≤b) (hbj : b^2≤j)
    (hlog : 2*(Real.log 2+2+2*c)≤Real.log j) :
    realSlope c j b-realSlope c j a≤ -(Real.log j/2)*(b-a) := by
  rcases hab.eq_or_lt with h|h
  · simp [h]
  have hlocal (x : ℝ) (hx : x∈Icc a b) :
      HasDerivAt (realSlope c j) (particleGradient c j x) x := by
    have hxp : 0<x := ha.trans_le hx.1
    have hsq : x^2≤j := (pow_le_pow_left₀ hxp.le hx.2 2).trans hbj
    exact realSlope_hasDerivAt c j x hxp.ne' (by linarith)
  have hcont : ContinuousOn (realSlope c j) (Icc a b) := fun x hx => (hlocal x hx).continuousAt.continuousWithinAt
  obtain ⟨x,hx,he⟩ := exists_hasDerivAt_eq_slope (realSlope c j) (particleGradient c j) h hcont
    (fun x hx => hlocal x ⟨hx.1.le,hx.2.le⟩)
  have hxp : 0<x := ha.trans hx.1
  have hsq := (pow_le_pow_left₀ hxp.le hx.2.le 2).trans hbj
  have hh := uniform_particle_gradient hj hsq hlog
  rw [he] at hh
  have hd := (div_le_iff₀ (sub_pos.mpr h)).mp hh
  linarith

end
end LinIsing.UISDC.Negative
