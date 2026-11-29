import IsingCommon.UISDCLocalBetaScale
import IsingCommon.ISOAngularJet
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! The negative-edge branch is obtained from the actual transfer equation.
Near b=cos φ its principal log of the upper root satisfies cosh g=W and
agrees on the physical side with the prescribed complete angular coefficient. -/
namespace LinIsing.UISDC.Negative
noncomputable section
open Set Filter Complex
open scoped Topology

def arcoshLift (W : ℂ) : ℂ := -Complex.log (ISO.upperRoot W)

theorem exp_neg_arcoshLift (W : ℂ) : exp (-arcoshLift W)=ISO.upperRoot W := by
  simp only [arcoshLift,neg_neg,Complex.exp_log (ISO.dispersion_ne_zero (ISO.upperRoot_solves W))]

theorem cosh_arcoshLift (W : ℂ) : cosh (arcoshLift W)=W := by
  have hn := ISO.dispersion_ne_zero (ISO.upperRoot_solves W)
  have he := ISO.dispersion_sum (ISO.upperRoot_solves W)
  unfold cosh arcoshLift
  simp only [Complex.exp_neg,neg_neg,exp_log hn]
  linear_combination he/2

theorem arcoshLift_at_angle {φ : ℝ} (h₀ : 0<φ) (hπ : φ<Real.pi) :
    arcoshLift (Real.cos φ:ℂ)=(φ:ℂ)*I := by
  rw [arcoshLift,ISO.upperRoot_at_angle_exp h₀ hπ,Complex.log_exp]
  · simp
  · simpa using (neg_lt_neg_iff.mpr hπ)
  · simp;linarith [Real.pi_pos]

theorem arcoshLift_analytic_at_angle {φ : ℝ} (h₀ : 0<φ) (hπ : φ<Real.pi) :
    AnalyticAt ℂ arcoshLift (Real.cos φ:ℂ) := by
  have hs : ISO.upperRoot (Real.cos φ:ℂ)∈slitPlane := Or.inr (by
    rw [ISO.upperRoot_im_at_angle h₀ hπ];exact (neg_neg_of_pos (Real.sin_pos_of_pos_of_lt_pi h₀ hπ)).ne)
  exact ((ISO.upperRoot_analyticAt_angle h₀ hπ).clog hs).neg

theorem physical_root_on_upper_near_angle {φ : ℝ} (h₀ : 0<φ) (hπ : φ<Real.pi) :
    ∀ᶠ W in 𝓝 (Real.cos φ:ℂ),0<W.im → exp (-arcoshLift W)=Angular.root W := by
  filter_upwards [ISO.upperRoot_eq_diskRoot_near_angle h₀ hπ] with W h hi
  rw [exp_neg_arcoshLift,h hi]
  have hu := ISO.diskRoot_spec (Or.inl hi.ne')
  exact (Angular.root_of_decaying hu.1 hu.2).symm

theorem arcoshLift_derivatives {φ : ℝ} (h₀ : 0<φ) (hπ : φ<Real.pi) :
    HasDerivAt arcoshLift (-I/(Real.sin φ:ℂ)) (Real.cos φ:ℂ) ∧
    HasDerivAt (deriv arcoshLift) (-I*(Real.cos φ:ℂ)/(Real.sin φ:ℂ)^3) (Real.cos φ:ℂ) := by
  let b : ℂ := Real.cos φ
  let s : ℂ := Real.sin φ
  have hA := arcoshLift_analytic_at_angle h₀ hπ
  have hs : s≠0 := Complex.ofReal_ne_zero.mpr (Real.sin_pos_of_pos_of_lt_pi h₀ hπ).ne'
  have hsh : sinh (arcoshLift b)=s*I := by
    rw [arcoshLift_at_angle h₀ hπ,sinh_mul_I,←ofReal_sin]
  have hsh0 : sinh (arcoshLift b)≠0 := hsh ▸ mul_ne_zero hs I_ne_zero
  have hD {u : ℂ} (h : AnalyticAt ℂ arcoshLift u) (hn : sinh (arcoshLift u)≠0) :
      deriv arcoshLift u=(sinh (arcoshLift u))⁻¹ := by
    have hc := h.differentiableAt.hasDerivAt.ccosh
    have hEq : (fun z : ℂ => cosh (arcoshLift z))=id := funext cosh_arcoshLift
    rw [hEq] at hc
    have hx := hc.unique (hasDerivAt_id u)
    field_simp
    simpa [mul_comm] using hx
  have hloc : deriv arcoshLift =ᶠ[𝓝 b] (fun z => (sinh (arcoshLift z))⁻¹) := by
    filter_upwards [hA.eventually_analyticAt,(Complex.continuous_sinh.continuousAt.comp hA.continuousAt).eventually_ne hsh0] with z hz hn using hD hz hn
  have h₁ := hA.differentiableAt.hasDerivAt.congr_deriv (hD hA hsh0)
  have h₂ := (h₁.csinh.inv hsh0).congr_of_eventuallyEq hloc
  constructor
  · apply h₁.congr_deriv
    rw [hsh]
    change (s*I)⁻¹= -I/s
    rw [mul_inv_rev,Complex.inv_I,div_eq_mul_inv]
  · apply h₂.congr_deriv
    rw [cosh_arcoshLift,hsh]
    change -(b*(s*I)⁻¹)/(s*I)^2= -I*b/s^3
    rw [mul_inv_rev,Complex.inv_I,mul_pow,I_sq]
    field_simp [hs]

end
end LinIsing.UISDC.Negative
