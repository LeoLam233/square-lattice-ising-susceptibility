import IsingCommon.ISODispersionJet
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-! Angular Hessian in the constrained affine collision chart in (8).
The phase is differentiated on real tangent lines, then compared to the
holomorphic physical product there to recover the complex tilted Hessian. -/
namespace LinIsing.ISO

noncomputable section
open Filter
open scoped Topology BigOperators

def tangentPhase {n : ℕ} (x q : ℝ) (v : Fin n → ℝ) (r : ℝ) : ℝ :=
  ∑ i, boundaryPhase x (q + r*v i)

def tangentPhaseSlope {n : ℕ} (x q : ℝ) (v : Fin n → ℝ) (r : ℝ) : ℝ :=
  ∑ i, phaseSlope x (q + r*v i) * v i

def tangentQ {n : ℕ} (v : Fin n → ℝ) : ℝ := ∑ i, (v i)^2

def angularDenominatorLine {n : ℕ} (σ : Sign) (x q : ℝ) (v : Fin n → ℝ) (z : ℂ) : ℂ :=
  1 - signValue σ * ∏ i, upperRoot ((x : ℂ) - Complex.cos ((q : ℂ) + z*(v i : ℂ)))

def matchingInterior {n : ℕ} (x q : ℝ) (v : Fin n → ℝ) (r : ℝ) : Prop :=
  ∀ i, |q+r*v i| < endpointAngle x

theorem matchingInterior_near_zero {n : ℕ} {x q : ℝ} (v : Fin n → ℝ)
    (hq : |q| < endpointAngle x) : ∀ᶠ r in 𝓝 0, matchingInterior x q v r := by
  apply (Filter.eventually_all).mpr
  intro i
  have h : Continuous (fun r : ℝ => |q+r*v i|) := by fun_prop
  exact h.continuousAt.eventually_lt continuousAt_const (by simpa using hq)

theorem tangentPhase_deriv {n : ℕ} {x q r : ℝ} (v : Fin n → ℝ)
    (h₀ : 0 < x) (h₂ : x < 2) (hr : matchingInterior x q v r) :
    HasDerivAt (tangentPhase x q v) (tangentPhaseSlope x q v r) r := by
  apply HasDerivAt.fun_sum
  intro i _
  have hl := (((hasDerivAt_id r).mul_const (v i)).const_add q)
  simpa [Function.comp_def] using (phase_hasDerivAt h₀ h₂ (hr i)).comp r hl

theorem tangentPhaseSlope_deriv_zero {n : ℕ} {x q : ℝ} (v : Fin n → ℝ)
    (h₀ : 0 < x) (h₂ : x < 2) (hq : |q| < endpointAngle x) :
    HasDerivAt (tangentPhaseSlope x q v) (phaseCurvature x q * tangentQ v) 0 := by
  have hq' (i : Fin n) : |q+(0:ℝ)*v i| < endpointAngle x := by simpa using hq
  unfold tangentPhaseSlope tangentQ
  rw [Finset.mul_sum]
  apply HasDerivAt.fun_sum
  intro i _
  have hl := (((hasDerivAt_id (0:ℝ)).mul_const (v i)).const_add q)
  have hs := ((phaseSlope_hasDerivAt h₀ h₂ (hq' i)).comp 0 hl).mul_const (v i)
  simpa [pow_two, mul_assoc] using hs

theorem tangentPhaseSlope_zero {n : ℕ} {x q : ℝ} {v : Fin n → ℝ}
    (hcon : ∑ i, v i = 0) : tangentPhaseSlope x q v 0 = 0 := by
  simp [tangentPhaseSlope, ← Finset.mul_sum, hcon]

theorem angularDenominatorLine_eq_exp {n : ℕ} (σ : Sign) {x q r : ℝ} (v : Fin n → ℝ)
    (h₀ : 0 < x) (h₂ : x < 2) (hr : matchingInterior x q v r) :
    angularDenominatorLine σ x q v (r : ℂ) =
      1-signValue σ * Complex.exp ((tangentPhase x q v r : ℂ)*(-Complex.I)) := by
  have hroot (i : Fin n) : upperRoot ((x : ℂ) - Complex.cos ((q : ℂ) + (r : ℂ)*(v i : ℂ))) =
      Complex.exp (((boundaryPhase x (q+r*v i) : ℝ) : ℂ)*(-Complex.I)) := by
    obtain ⟨ha,hb,hcos⟩ := interior_phase h₀ h₂ (hr i)
    rw [← Complex.ofReal_mul, ← Complex.ofReal_add, ← Complex.ofReal_cos,
      ← Complex.ofReal_sub, ← hcos, upperRoot_at_angle_exp ha hb]
    simp
  unfold angularDenominatorLine tangentPhase
  simp_rw [hroot]
  rw [← Complex.exp_sum]
  push_cast
  rw [Finset.sum_mul]

def phaseExponential {n : ℕ} (x q : ℝ) (v : Fin n → ℝ) (r : ℝ) : ℂ :=
  Complex.exp ((tangentPhase x q v r : ℂ)*(-Complex.I))

theorem phaseExponential_deriv {n : ℕ} {x q r : ℝ} (v : Fin n → ℝ)
    (h₀ : 0 < x) (h₂ : x < 2) (hr : matchingInterior x q v r) :
    HasDerivAt (phaseExponential x q v)
      (phaseExponential x q v r * ((tangentPhaseSlope x q v r : ℂ)*(-Complex.I))) r :=
  (((tangentPhase_deriv v h₀ h₂ hr).ofReal_comp).mul_const (-Complex.I)).cexp

theorem phaseExponential_collision {n : ℕ} {σ : Sign} {x q : ℝ} (v : Fin n → ℝ)
    (h₀ : 0 < x) (h₂ : x < 2) (hc : isCollision σ x n q) :
    signValue σ * phaseExponential x q v 0 = 1 := by
  have hr : matchingInterior x q v 0 := fun i => by simpa using hc.1
  have he := angularDenominatorLine_eq_exp σ v h₀ h₂ hr
  have hz : angularDenominatorLine σ x q v 0 = 0 := by
    unfold angularDenominatorLine
    simp only [zero_mul, add_zero, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    obtain ⟨ha,hb,hcos⟩ := interior_phase h₀ h₂ hc.1
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sub, ← hcos, resonant_upperRoot_power ha hb hc.2.2,
      ← pow_two, signValue_sq, sub_self]
  rw [Complex.ofReal_zero, hz] at he
  exact (sub_eq_zero.mp he.symm).symm

/-- An analytic complex denominator can be differentiated along the real
axis, including its first derivative, to identify its full complex 2-jet. -/
theorem holomorphic_jet_of_real_axis {F : ℂ → ℂ} (hF : AnalyticAt ℂ F 0)
    {a b : ℂ} (h₁ : HasDerivAt (fun r : ℝ => F (r : ℂ)) a 0)
    (h₂ : HasDerivAt (deriv (fun r : ℝ => F (r : ℂ))) b 0) :
    HasDerivAt F a 0 ∧ HasDerivAt (deriv F) b 0 := by
  have h₁C := hF.differentiableAt.hasDerivAt
  have hr : HasDerivAt (fun r : ℝ => F (r : ℂ)) (deriv F 0) 0 := by
    simpa using (show HasDerivAt F (deriv F 0) ((0 : ℝ) : ℂ) from by simpa using h₁C).comp_ofReal
  have hne : ∀ᶠ r : ℝ in 𝓝 0, AnalyticAt ℂ F (r : ℂ) :=
    (Complex.continuous_ofReal.tendsto 0).eventually (by simpa using hF.eventually_analyticAt)
  have he : deriv (fun r : ℝ => F (r : ℂ)) =ᶠ[𝓝 0] fun r => deriv F (r : ℂ) := by
    filter_upwards [hne] with r h
    exact h.differentiableAt.hasDerivAt.comp_ofReal.deriv
  have hr₂ := h₂.congr_of_eventuallyEq he.symm
  have hd := hF.deriv.differentiableAt.hasDerivAt
  have hrC₂ : HasDerivAt (fun r : ℝ => deriv F (r : ℂ)) (deriv (deriv F) 0) 0 := by
    simpa using (show HasDerivAt (deriv F) (deriv (deriv F) 0) ((0 : ℝ) : ℂ) from by simpa using hd).comp_ofReal
  exact ⟨h₁C.congr_deriv (hr.unique h₁), hd.congr_deriv (hrC₂.unique hr₂)⟩

theorem upperRoot_analyticAt_angle {ψ : ℝ} (ha : 0 < ψ) (hb : ψ < Real.pi) :
    AnalyticAt ℂ upperRoot (Real.cos ψ : ℂ) := by
  have hz : 1 - (Real.cos ψ : ℂ)^2 ∈ Complex.slitPlane := by
    rw [show 1 - (Real.cos ψ : ℂ)^2 = (((Real.sin ψ)^2 : ℝ) : ℂ) by
      exact_mod_cast (show 1 - Real.cos ψ ^ 2 = Real.sin ψ ^ 2 by linarith [Real.sin_sq_add_cos_sq ψ])]
    exact Or.inl (by exact sq_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi ha hb))
  have hbase : AnalyticAt ℂ (fun z : ℂ => 1-z^2) (Real.cos ψ : ℂ) := by fun_prop
  exact analyticAt_id.sub (analyticAt_const.mul (hbase.cpow analyticAt_const hz))

theorem angularDenominatorLine_analyticAt_zero {n : ℕ} (σ : Sign) {x q : ℝ} (v : Fin n → ℝ)
    (h₀ : 0 < x) (h₂ : x < 2) (hq : |q| < endpointAngle x) :
    AnalyticAt ℂ (angularDenominatorLine σ x q v) 0 := by
  unfold angularDenominatorLine
  apply analyticAt_const.sub
  apply analyticAt_const.mul
  apply Finset.analyticAt_fun_prod
  intro i _
  obtain ⟨ha,hb,hc⟩ := interior_phase h₀ h₂ hq
  have hroot : AnalyticAt ℂ upperRoot ((x : ℂ) - Complex.cos ((q : ℂ) + (0 : ℂ)*(v i : ℂ))) := by
    rw [zero_mul, add_zero, ← Complex.ofReal_cos, ← Complex.ofReal_sub, ← hc]
    exact upperRoot_analyticAt_angle ha hb
  have hz : AnalyticAt ℂ (fun z : ℂ => (x : ℂ) - Complex.cos ((q : ℂ) + z*(v i : ℂ))) 0 := by fun_prop
  exact hroot.comp (f := fun z : ℂ => (x : ℂ) - Complex.cos ((q : ℂ) + z*(v i : ℂ))) hz

theorem angularDenominatorLine_real_jet {n : ℕ} {σ : Sign} {x q : ℝ} {v : Fin n → ℝ}
    (h₀ : 0 < x) (h₂ : x < 2) (hc : isCollision σ x n q) (hcon : ∑ i, v i = 0) :
    HasDerivAt (fun r : ℝ => angularDenominatorLine σ x q v (r : ℂ)) 0 0 ∧
    HasDerivAt (deriv (fun r : ℝ => angularDenominatorLine σ x q v (r : ℂ)))
      (Complex.I * ((phaseCurvature x q * tangentQ v : ℝ) : ℂ)) 0 := by
  let e := phaseExponential x q v
  let T := tangentPhaseSlope x q v
  have hT : T 0 = 0 := tangentPhaseSlope_zero hcon
  have hcenter : matchingInterior x q v 0 := fun i => by simpa using hc.1
  have hE (r : ℝ) (hr : matchingInterior x q v r) : HasDerivAt e (e r * ((T r : ℂ)*(-Complex.I))) r :=
    phaseExponential_deriv v h₀ h₂ hr
  have hloc : (fun r : ℝ => angularDenominatorLine σ x q v (r : ℂ)) =ᶠ[𝓝 0]
      fun r => 1-signValue σ * e r :=
    (matchingInterior_near_zero v hc.1).mono fun _ hr => angularDenominatorLine_eq_exp σ v h₀ h₂ hr
  have hder (r : ℝ) (hr : matchingInterior x q v r) :
      HasDerivAt (fun a : ℝ => 1-signValue σ * e a) (-(signValue σ*(e r * ((T r : ℂ)*(-Complex.I))))) r :=
    ((hE r hr).const_mul (signValue σ)).const_sub 1
  have ht0 := hder 0 hcenter
  constructor
  · apply HasDerivAt.congr_of_eventuallyEq _ hloc
    simpa [hT] using ht0
  · have hloc' : deriv (fun r : ℝ => angularDenominatorLine σ x q v (r : ℂ)) =ᶠ[𝓝 0]
        fun r => -(signValue σ * (e r * ((T r : ℂ)*(-Complex.I)))) := by
      filter_upwards [hloc.eventuallyEq_nhds, matchingInterior_near_zero v hc.1] with r he hr
      exact he.deriv_eq.trans (hder r hr).deriv
    have ht := (tangentPhaseSlope_deriv_zero v h₀ h₂ hc.1).ofReal_comp.mul_const (-Complex.I)
    have hz := (((hE 0 hcenter).mul ht).const_mul (signValue σ)).neg
    have hsig : signValue σ * e 0 = 1 := phaseExponential_collision v h₀ h₂ hc
    apply HasDerivAt.congr_of_eventuallyEq _ hloc'
    apply hz.congr_deriv
    change -(signValue σ * ((e 0 * ((T 0 : ℂ)*(-Complex.I))) * ((T 0 : ℂ)*(-Complex.I)) + e 0 * _)) = _
    simp only [hT, Complex.ofReal_zero, zero_mul, mul_zero, zero_add]
    rw [← mul_assoc, hsig, one_mul]
    ring

/-- The true constrained graph uses q_i=q₀+L*z*v_i with a common complex
L. Its complete angular Hessian on a real tangent vector is the complex
quadratic form i*g″(q₀)*L²*sum(v_i²), as in (8). -/
theorem collision_graph_angular_jet {n : ℕ} {σ : Sign} {x q : ℝ} {v : Fin n → ℝ}
    (L : ℂ) (h₀ : 0 < x) (h₂ : x < 2) (hc : isCollision σ x n q) (hcon : ∑ i, v i = 0) :
    let F := fun z : ℂ => angularDenominatorLine σ x q v (z*L)
    HasDerivAt F 0 0 ∧ HasDerivAt (deriv F)
      (Complex.I * ((phaseCurvature x q * tangentQ v : ℝ) : ℂ) * L^2) 0 := by
  dsimp only
  let A := angularDenominatorLine σ x q v
  have hA : AnalyticAt ℂ A 0 := angularDenominatorLine_analyticAt_zero σ v h₀ h₂ hc.1
  obtain ⟨hr,hr'⟩ := angularDenominatorLine_real_jet h₀ h₂ hc hcon
  obtain ⟨ha,ha'⟩ := holomorphic_jet_of_real_axis hA hr hr'
  have hz (z : ℂ) : HasDerivAt (fun w : ℂ => w*L) L z := by simpa using (hasDerivAt_id z).mul_const L
  have hcomp (z : ℂ) (hz' : DifferentiableAt ℂ A (z*L)) :
      HasDerivAt (fun w : ℂ => A (w*L)) (deriv A (z*L)*L) z := hz'.hasDerivAt.comp (h := fun w : ℂ => w*L) (h₂ := A) z (hz z)
  constructor
  · have hc' : HasDerivAt A 0 ((0:ℂ)*L) := by simpa using ha
    simpa [A, Function.comp_def] using hc'.comp 0 (hz 0)
  · have hnear : ∀ᶠ z in 𝓝 (0:ℂ), AnalyticAt ℂ A (z*L) :=
      (hz 0).continuousAt.tendsto.eventually (by simpa using hA.eventually_analyticAt)
    have he : deriv (fun w : ℂ => A (w*L)) =ᶠ[𝓝 0] fun z => deriv A (z*L)*L :=
      hnear.mono fun z hz' => (hcomp z hz'.differentiableAt).deriv
    apply HasDerivAt.congr_of_eventuallyEq _ he
    have hd : HasDerivAt (deriv A) (Complex.I * ((phaseCurvature x q * tangentQ v : ℝ) : ℂ)) ((0 : ℂ)*L) := by
      simpa using ha'
    simpa [pow_two, mul_assoc] using ((hd.comp 0 (hz 0)).mul_const L)

end
end LinIsing.ISO
