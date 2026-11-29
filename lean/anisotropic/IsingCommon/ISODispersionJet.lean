import IsingCommon.ISOContinuation
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-! Differentiate the physical boundary dispersion on the open oscillatory interval.
The high-particle Gaussian contour and the fixed-particle collision Hessian both
use strict concavity (239–251). The first complex-energy derivative below acts on
the actual product of roots in the denominator D (361–367). -/
namespace LinIsing.ISO

noncomputable section
open Filter
open scoped Topology

def phaseSlope (x q : ℝ) := -Real.sin q / Real.sin (boundaryPhase x q)

def phaseCurvature (x q : ℝ) :=
  -x * (1 - Real.cos q * Real.cos (boundaryPhase x q)) / (Real.sin (boundaryPhase x q))^3

theorem phase_hasDerivAt {x q : ℝ} (h₀ : 0 < x) (h₂ : x < 2)
    (hq : |q| < endpointAngle x) :
    HasDerivAt (boundaryPhase x) (phaseSlope x q) q := by
  obtain ⟨hψ₀, hψπ, _⟩ := interior_phase h₀ h₂ hq
  have hl := Real.arccos_lt_pi.mp hψπ
  have hr := Real.arccos_pos.mp hψ₀
  have hd := (Real.hasDerivAt_arccos hl.ne' hr.ne).comp q ((Real.hasDerivAt_cos q).const_sub x)
  convert hd using 1 <;> try rfl
  unfold phaseSlope boundaryPhase
  rw [Real.sin_arccos]
  ring

theorem phaseSlope_hasDerivAt {x q : ℝ} (h₀ : 0 < x) (h₂ : x < 2)
    (hq : |q| < endpointAngle x) :
    HasDerivAt (phaseSlope x) (phaseCurvature x q) q := by
  obtain ⟨hψ₀, hψπ, hc⟩ := interior_phase h₀ h₂ hq
  have hs := (Real.sin_pos_of_pos_of_lt_pi hψ₀ hψπ).ne'
  have hg := phase_hasDerivAt h₀ h₂ hq
  have h := (Real.hasDerivAt_sin q).neg.div
    ((Real.hasDerivAt_sin (boundaryPhase x q)).comp q hg) hs
  convert h using 1 <;> try rfl
  unfold phaseCurvature phaseSlope
  simp only [Function.comp_apply, Pi.neg_apply]
  field_simp [hs]
  have ha := Real.sin_sq_add_cos_sq q
  have hb := Real.sin_sq_add_cos_sq (boundaryPhase x q)
  have hx : x = Real.cos q + Real.cos (boundaryPhase x q) := by linarith
  generalize Real.cos (boundaryPhase x q) = B at *
  generalize Real.sin (boundaryPhase x q) = T at *
  generalize Real.cos q = A at *
  generalize Real.sin q = S at *
  rw [hx]
  linear_combination B * ha + A * hb

theorem phaseCurvature_neg {x q : ℝ} (h₀ : 0 < x) (h₂ : x < 2)
    (hq : |q| < endpointAngle x) : phaseCurvature x q < 0 := by
  obtain ⟨hψ₀, hψπ, hc⟩ := interior_phase h₀ h₂ hq
  have hcos : |Real.cos (boundaryPhase x q)| < 1 := by
    rw [hc, abs_lt]
    exact ⟨Real.arccos_lt_pi.mp hψπ, Real.arccos_pos.mp hψ₀⟩
  have hbound : Real.cos q * Real.cos (boundaryPhase x q) < 1 := calc
    _ ≤ |Real.cos q * Real.cos (boundaryPhase x q)| := le_abs_self _
    _ = |Real.cos q| * |Real.cos (boundaryPhase x q)| := abs_mul _ _
    _ ≤ 1 * |Real.cos (boundaryPhase x q)| :=
      mul_le_mul_of_nonneg_right (abs_le.mpr ⟨Real.neg_one_le_cos q, Real.cos_le_one q⟩) (abs_nonneg _)
    _ < 1 := by simpa using hcos
  have hs := Real.sin_pos_of_pos_of_lt_pi hψ₀ hψπ
  exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos h₀) (sub_pos.mpr hbound))
    (pow_pos hs 3)

theorem second_derivative_phase {x q : ℝ} (h₀ : 0 < x) (h₂ : x < 2)
    (hq : |q| < endpointAngle x) :
    deriv (deriv (boundaryPhase x)) q = phaseCurvature x q := by
  have he : deriv (boundaryPhase x) =ᶠ[𝓝 q] phaseSlope x := by
    have hu : ∀ᶠ r in 𝓝 q, |r| < endpointAngle x :=
      continuous_abs.continuousAt.eventually_lt continuousAt_const hq
    exact hu.mono fun r hr => (phase_hasDerivAt h₀ h₂ hr).deriv
  rw [he.deriv_eq]
  exact (phaseSlope_hasDerivAt h₀ h₂ hq).deriv

theorem upperRoot_hasDerivAt_angle {ψ : ℝ} (h₀ : 0 < ψ) (hπ : ψ < Real.pi) :
    HasDerivAt upperRoot
      (upperRoot (Real.cos ψ : ℂ) * Complex.I / (Real.sin ψ : ℂ)) (Real.cos ψ : ℂ) := by
  let w : ℂ := Real.cos ψ
  let u := upperRoot w
  have hsR := Real.sin_pos_of_pos_of_lt_pi h₀ hπ
  have hs : (Real.sin ψ : ℂ) ≠ 0 := by exact_mod_cast hsR.ne'
  have hz : 1 - w^2 ∈ Complex.slitPlane := by
    have he : 1 - w^2 = (((Real.sin ψ)^2 : ℝ) : ℂ) := by
      dsimp only [w]
      exact_mod_cast (show 1 - Real.cos ψ ^ 2 = Real.sin ψ ^ 2 by
        linarith [Real.sin_sq_add_cos_sq ψ])
    rw [he]
    exact Or.inl (by exact sq_pos_of_pos hsR)
  have hd : DifferentiableAt ℂ upperRoot w := by
    have hb : DifferentiableAt ℂ (fun z : ℂ => 1 - z^2) w := by fun_prop
    have hp := hb.cpow_const (c := (2⁻¹ : ℂ)) hz
    exact differentiableAt_id.sub ((differentiableAt_const Complex.I).mul hp)
  have hv := hd.hasDerivAt
  have hq := (((hv.pow 2).sub (((hasDerivAt_id w).const_mul 2).mul hv)).add_const 1)
  have hfun : (fun W : ℂ => upperRoot W^2 - 2 * W * upperRoot W + 1) = fun _ => 0 :=
    funext upperRoot_solves
  have hz' : HasDerivAt (fun W : ℂ => upperRoot W^2 - 2 * W * upperRoot W + 1) 0 w := by
    rw [hfun]
    exact hasDerivAt_const _ _
  have eq := hq.unique hz'
  change (2 : ℕ) * u ^ (2 - 1) * deriv upperRoot w -
    (2 * 1 * u + 2 * w * deriv upperRoot w) = 0 at eq
  norm_num only [Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one] at eq
  have hval : u = w - Complex.I * (Real.sin ψ : ℂ) := upperRoot_at_angle h₀ hπ
  apply hv.congr_deriv
  change deriv upperRoot w = u * Complex.I / (Real.sin ψ : ℂ)
  apply (eq_div_iff hs).mpr
  have hId : Complex.I^2 = -1 := Complex.I_sq
  linear_combination (norm := ring_nf) ((Complex.I / 2) * eq -
    Complex.I * deriv upperRoot w * hval + (Real.sin ψ : ℂ) * deriv upperRoot w * hId)

def collisionDenominatorOnAxis (σ : Sign) (n : ℕ) (q : ℝ) (E : ℂ) : ℂ :=
  1 - signValue σ * (upperRoot (E - Complex.cos (q : ℂ)))^n

/-- With every angular variable fixed at the actual collision point,
the energy derivative of D is −i n/sin ψ and D(x)=0, including mixed
and diagonal collisions. -/
theorem collisionDenominator_axis_jet {σ : Sign} {n : ℕ} {x q : ℝ}
    (hn : 0 < n) (h₀ : 0 < x) (h₂ : x < 2) (hc : isCollision σ x n q) :
    collisionDenominatorOnAxis σ n q x = 0 ∧
      HasDerivAt (collisionDenominatorOnAxis σ n q)
        (-Complex.I * n / (Real.sin (boundaryPhase x q) : ℂ)) (x : ℂ) := by
  let ψ := boundaryPhase x q
  obtain ⟨ha, hb, he⟩ := interior_phase h₀ h₂ hc.1
  have hW : (x : ℂ) - Complex.cos (q : ℂ) = (Real.cos ψ : ℂ) := by
    rw [show Real.cos ψ = x - Real.cos q from he, Complex.ofReal_sub, Complex.ofReal_cos]
  let u := upperRoot (Real.cos ψ : ℂ)
  have hup : u ^ n = signValue σ := resonant_upperRoot_power ha hb hc.2.2
  have hs : signValue σ * u ^ n = 1 := by rw [hup, ← pow_two, signValue_sq]
  have hr : HasDerivAt (fun E : ℂ => upperRoot (E - Complex.cos (q : ℂ)))
      (u * Complex.I / (Real.sin ψ : ℂ)) (x : ℂ) := by
    have hw : HasDerivAt upperRoot (u * Complex.I / (Real.sin ψ : ℂ))
        ((x : ℂ) - Complex.cos (q : ℂ)) := by
      rw [hW]
      exact upperRoot_hasDerivAt_angle ha hb
    exact hw.comp_sub_const (x : ℂ) (Complex.cos (q : ℂ))
  constructor
  · unfold collisionDenominatorOnAxis
    rw [hW, show upperRoot (Real.cos ψ : ℂ) = u from rfl, hs, sub_self]
  · have hd := ((hr.pow n).const_mul (signValue σ)).const_sub 1
    apply hd.congr_deriv
    simp only [hW]
    change -(signValue σ * ((n : ℂ) * u ^ (n - 1) * (u * Complex.I / (Real.sin ψ : ℂ)))) =
      -Complex.I * n / (Real.sin ψ : ℂ)
    calc
      _ = -(signValue σ * (u^(n-1) * u)) * (n : ℂ) * Complex.I / (Real.sin ψ : ℂ) := by ring
      _ = _ := by rw [pow_sub_one_mul hn.ne', hs]; ring

theorem collision_quadratic_constants_pos {σ : Sign} {n : ℕ} {x q : ℝ}
    (hn : 0 < n) (h₀ : 0 < x) (h₂ : x < 2) (hc : isCollision σ x n q) :
    0 < (n : ℝ) / Real.sin (boundaryPhase x q) ∧ 0 < -phaseCurvature x q / 2 := by
  obtain ⟨ha, hb, _⟩ := interior_phase h₀ h₂ hc.1
  exact ⟨div_pos (by exact_mod_cast hn) (Real.sin_pos_of_pos_of_lt_pi ha hb),
    div_pos (neg_pos.mpr (phaseCurvature_neg h₀ h₂ hc.1)) (by norm_num)⟩

end
end LinIsing.ISO
