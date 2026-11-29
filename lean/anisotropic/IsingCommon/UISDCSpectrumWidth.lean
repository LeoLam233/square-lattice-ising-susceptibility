import IsingCommon.UISDCSpectrumTaylor
import IsingCommon.UISDCLineGeometry

/-! Quadratic separation on the two inverse profiles of the actual critical point. -/
noncomputable section
namespace LinIsing.UISDC.SliceSpectrum
open Filter Asymptotics Function Lines Profiles Targets
open scoped Topology

private theorem hasDP (r x : ℝ) : HasDerivAt (profileP r)
    (Real.sinh x * Real.tanh (r*x) + r * Real.cosh x / Real.cosh (r*x)^2) x := by
  rw [show profileP r=profile 1 r by funext v; simp [profileP,profile]]
  simpa using profile_hasDerivAt 1 r x

private theorem hasDQ (r x : ℝ) : HasDerivAt (profileQ r)
    (r * Real.sinh (r*x) * Real.tanh x + Real.cosh (r*x) / Real.cosh x^2) x := by
  rw [show profileQ r=profile r 1 by funext v; simp [profileQ,profile]]
  simpa using profile_hasDerivAt r 1 x

private theorem invQ_one {r : ℝ} (hr : 0<r) : invFun (profileQ r) 1=critical r := by
  apply (profileQ_bijection hr).1.injective
  rw [rightInverse_invFun (profileQ_bijection hr).2,(critical_profile hr).2.2.2.1]

theorem critical_hyperbolic_values {lam : ℝ} (hlam : 0 < lam) :
    Real.sinh (lam * critical lam) = 1 / Real.sinh (critical lam) ∧
      Real.cosh (lam * critical lam) =
        Real.cosh (critical lam) / Real.sinh (critical lam) := by
  have hx := (critical_profile hlam).1
  have hh := (Real.sinh_pos_iff.mpr hx).ne'
  have hc := (Real.cosh_pos (critical lam)).ne'
  constructor
  · apply (eq_div_iff hh).mpr
    simpa only [mul_comm] using (critical_profile hlam).2.1
  · have hq := (critical_profile hlam).2.2.2.1
    rw [profileQ, Real.tanh_eq_sinh_div_cosh, ← mul_div_assoc] at hq
    exact (eq_div_iff hh).mpr ((div_eq_one_iff_eq hc).mp hq)

/-- The two derivative values displayed in the manuscript, expressed
using its `h=sinh(z_c)` and `c=cosh(z_c)`. -/
theorem critical_profile_derivatives {lam : ℝ} (hlam : 0 < lam) :
    deriv (profileP lam) (critical lam) =
        Real.sinh (critical lam) * (1 + lam * Real.sinh (critical lam)) /
          Real.cosh (critical lam) ∧
      deriv (profileQ lam) (critical lam) =
        (1 + lam * Real.sinh (critical lam)) /
          (Real.sinh (critical lam) * Real.cosh (critical lam)) := by
  have hh := (Real.sinh_pos_iff.mpr ((critical_profile hlam).1)).ne'
  have hc := (Real.cosh_pos (critical lam)).ne'
  obtain ⟨hsh, hch⟩ := critical_hyperbolic_values hlam
  constructor
  · rw [(hasDP lam (critical lam)).deriv,
      Real.tanh_eq_sinh_div_cosh, hsh, hch]
    field_simp
  · rw [(hasDQ lam (critical lam)).deriv,
      Real.tanh_eq_sinh_div_cosh, hsh, hch]
    field_simp
    ring

theorem critical_inverse_profile_derivatives {r : ℝ} (hr : 0<r) :
    deriv (invFun (profileP r)) 1=(deriv (profileP r) (critical r))⁻¹ ∧
    deriv (invFun (profileQ r)) 1=(deriv (profileQ r) (critical r))⁻¹ := by
  have hp : 0<deriv (profileP r) (critical r) := by
    rw [(critical_profile_derivatives hr).1]
    have hx := Real.sinh_pos_iff.mpr (critical_profile hr).1
    positivity
  have hq : 0<deriv (profileQ r) (critical r) := by
    rw [(critical_profile_derivatives hr).2]
    have hx := Real.sinh_pos_iff.mpr (critical_profile hr).1
    positivity
  constructor
  · apply HasDerivAt.deriv
    apply HasDerivAt.of_local_left_inverse (inverse_P_analytic hr 1).continuousAt _ hp.ne'
      (.of_forall (rightInverse_invFun (profileP_bijection hr).2))
    exact (hasDP r (critical r)).differentiableAt.hasDerivAt
  · apply HasDerivAt.deriv
    apply HasDerivAt.of_local_left_inverse (inverse_Q_analytic hr 1).continuousAt _ hq.ne'
      (.of_forall (rightInverse_invFun (profileQ_bijection hr).2))
    rw [invQ_one hr]
    exact (hasDQ r (critical r)).differentiableAt.hasDerivAt

/-- The first original edge has the stated `O(b⁴)` remainder. -/
theorem critical_first_edge_quartic {lam : ℝ} (hlam : 0 < lam) :
    (fun b : ℝ => signedP lam b - critical lam +
      b ^ 2 / (2 * deriv (profileP lam) (critical lam)))
      =O[𝓝 0] (fun b => b ^ 4) := by
  have hh := analytic_comp_cosine_quartic (inverse_P_analytic hlam 1) 1
  apply hh.congr_left
  intro b
  simp only [one_mul, one_pow, mul_one, (critical_inverse_profile_derivatives hlam).1]
  change invFun (profileP lam) (Real.cos b) - critical lam +
    (deriv (profileP lam) (critical lam))⁻¹ / 2 * b ^ 2 = _
  unfold signedP
  ring

/-- The second original edge retains its factor `lambda²` and the same
fourth-order remainder. -/
theorem critical_second_edge_quartic {lam : ℝ} (hlam : 0 < lam) :
    (fun b : ℝ => signedQ lam b - critical lam +
      lam ^ 2 * b ^ 2 / (2 * deriv (profileQ lam) (critical lam)))
      =O[𝓝 0] (fun b => b ^ 4) := by
  have hh := analytic_comp_cosine_quartic (inverse_Q_analytic hlam 1) lam
  apply hh.congr_left
  intro b
  rw [(critical_inverse_profile_derivatives hlam).2, invQ_one hlam]
  unfold signedQ
  ring

theorem critical_width_coefficient_identity {lam : ℝ} (hlam : 0 < lam) :
    lam ^ 2 / (2 * deriv (profileQ lam) (critical lam)) -
      1 / (2 * deriv (profileP lam) (critical lam)) =
      (lam * (Real.cosh (lam * critical lam) / Real.sinh (lam * critical lam)) -
        Real.cosh (critical lam) / Real.sinh (critical lam)) / 2 := by
  have hh := (Real.sinh_pos_iff.mpr ((critical_profile hlam).1)).ne'
  have hc := (Real.cosh_pos (critical lam)).ne'
  have hden : 1 + lam * Real.sinh (critical lam) ≠ 0 := by
    have hs := Real.sinh_pos_iff.mpr ((critical_profile hlam).1)
    positivity
  rw [(critical_profile_derivatives hlam).1, (critical_profile_derivatives hlam).2,
    (critical_hyperbolic_values hlam).1, (critical_hyperbolic_values hlam).2]
  field_simp
  ring

/-- The exact quadratic opening of the spectral region, with the original
displayed hyperbolic-cotangent coefficient and the original `O(b⁴)` error. -/
theorem critical_spectral_width_quartic {lam : ℝ} (hlam : 0 < lam) :
    (fun b : ℝ => |signedP lam b - signedQ lam b| -
      (1 / 2 : ℝ) *
        |lam * (Real.cosh (lam * critical lam) / Real.sinh (lam * critical lam)) -
          Real.cosh (critical lam) / Real.sinh (critical lam)| * b ^ 2)
      =O[𝓝 0] (fun b => b ^ 4) := by
  let d := lam ^ 2 / (2 * deriv (profileQ lam) (critical lam)) -
    1 / (2 * deriv (profileP lam) (critical lam))
  have hd : (fun b : ℝ => signedP lam b - signedQ lam b - d * b ^ 2)
      =O[𝓝 0] (fun b => b ^ 4) := by
    apply ((critical_first_edge_quartic hlam).sub (critical_second_edge_quartic hlam)).congr_left
    intro b
    dsimp [d]
    ring
  have hnorm : ∀ b : ℝ,
      ‖|signedP lam b - signedQ lam b| - |d| * b ^ 2‖ ≤
        ‖signedP lam b - signedQ lam b - d * b ^ 2‖ := by
    intro b
    have h := abs_abs_sub_abs_le_abs_sub
      (signedP lam b - signedQ lam b) (d * b ^ 2)
    rw [abs_mul, abs_of_nonneg (sq_nonneg b)] at h
    simpa only [Real.norm_eq_abs] using h
  have hw := (isBigO_of_le (𝓝 0) hnorm).trans hd
  have hc : |d| = (1 / 2 : ℝ) *
        |lam * (Real.cosh (lam * critical lam) / Real.sinh (lam * critical lam)) -
          Real.cosh (critical lam) / Real.sinh (critical lam)| := by
    rw [show d = _ from critical_width_coefficient_identity hlam, abs_div]
    norm_num
    ring
  simpa only [hc] using hw

/-- The scaled hyperbolic cotangent controlling the anisotropic opening. -/
def openingScaledCoth (t : ℝ) : ℝ := t*Real.cosh t/Real.sinh t

theorem openingScaledCoth_hasDerivAt {t : ℝ} (ht : 0<t) :
    HasDerivAt openingScaledCoth
      ((Real.sinh t*Real.cosh t-t)/Real.sinh t^2) t := by
  have hn : Real.sinh t≠0 := (Real.sinh_pos_iff.mpr ht).ne'
  have h := ((hasDerivAt_id t).mul (Real.hasDerivAt_cosh t)).div
    (Real.hasDerivAt_sinh t) hn
  have he : (1*Real.cosh t+t*Real.sinh t)*Real.sinh t-
      t*Real.cosh t*Real.cosh t=Real.sinh t*Real.cosh t-t := by
    linear_combination -t*(Real.cosh_sq_sub_sinh_sq t)
  change HasDerivAt openingScaledCoth
    (((1*Real.cosh t+t*Real.sinh t)*Real.sinh t-
      t*Real.cosh t*Real.cosh t)/Real.sinh t^2) t at h
  rwa [he] at h

theorem openingScaledCoth_deriv_pos {t : ℝ} (ht : 0<t) :
    0<deriv openingScaledCoth t := by
  rw [(openingScaledCoth_hasDerivAt ht).deriv]
  have hh := Real.self_lt_sinh_iff.mpr (show 0<2*t by positivity)
  rw [Real.sinh_two_mul] at hh
  apply div_pos _ (sq_pos_of_pos (Real.sinh_pos_iff.mpr ht))
  linarith

theorem openingScaledCoth_strictMonoOn : StrictMonoOn openingScaledCoth (Set.Ioi 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioi 0)
  · intro t ht
    exact (openingScaledCoth_hasDerivAt ht).continuousAt.continuousWithinAt
  · intro t ht
    exact openingScaledCoth_deriv_pos (by simpa only [interior_Ioi,Set.mem_Ioi] using ht)

/-- The displayed width coefficient is strictly positive for every strict
positive anisotropy, using the actual critical point. -/
theorem anisotropic_opening_coefficient_pos {lam : ℝ} (hlam : 0<lam) (hne : lam≠1) :
    0<(1/2:ℝ)*|lam*(Real.cosh (lam*critical lam)/Real.sinh (lam*critical lam))-
      Real.cosh (critical lam)/Real.sinh (critical lam)| := by
  have hx := (critical_profile hlam).1
  have hlx := mul_pos hlam hx
  have harg : lam*critical lam≠critical lam := by
    intro h
    apply hne
    nlinarith
  have hneq := openingScaledCoth_strictMonoOn.injOn.ne hlx hx harg
  have hc : lam*(Real.cosh (lam*critical lam)/Real.sinh (lam*critical lam))-
      Real.cosh (critical lam)/Real.sinh (critical lam)≠0 := by
    intro h
    apply hneq
    unfold openingScaledCoth
    have hh := congrArg (fun a : ℝ=>critical lam*a) (sub_eq_zero.mp h)
    convert hh using 1 <;> ring
  exact mul_pos (by norm_num) (abs_pos.mpr hc)

end LinIsing.UISDC.SliceSpectrum
