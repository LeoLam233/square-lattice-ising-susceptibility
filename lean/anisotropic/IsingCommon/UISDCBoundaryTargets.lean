import IsingCommon.UISDCLocalUnifiedTargets
import Mathlib.Topology.OpenPartialHomeomorph.IsImage
import Mathlib.Topology.UnitInterval

/-! Joint boundary, collar separant criterion, and Euler derivation. These
are closed specifications to be proved, including the transverse uniform family. -/

noncomputable section
namespace LinIsing.UISDC.Targets
open Set Filter
open scoped Topology BigOperators

def upperHalf (U : Set ℂ) := {t ∈ U | 0 < t.im}
def closedHalf (U : Set ℂ) := {t ∈ U | 0 ≤ t.im}
def realArc (U : Set ℂ) := {t ∈ U | t.im = 0}

/-- Collars can depend on r; obstruction is measured on the indicated side
even if a second component of D reaches the same boundary arc. -/
def denseObstructionCollar (D : Set ℂ) (f : ℂ → ℂ) (r : ℕ) : Prop :=
  ∃ a > (0 : ℝ), ∃ ψ : ℂ → ℂ, let U := Metric.ball (0 : ℂ) a
    AnalyticOnNhd ℂ ψ U ∧ InjOn ψ U ∧ (∀ z ∈ U, deriv ψ z ≠ 0) ∧
    ψ '' upperHalf U ⊆ D ∧
    (∃ V : Set ℂ, IsOpen V ∧ ψ '' realArc U = frontier D ∩ V) ∧
    (∀ j ≤ r, ∃ g : ℂ → ℂ, ContinuousOn g (ψ '' closedHalf U) ∧
      EqOn g (iteratedDeriv j f) (ψ '' upperHalf U)) ∧
    ψ '' realArc U ⊆ closure {q ∈ ψ '' realArc U | ¬ Extends (ψ '' upperHalf U) f q}

def separantCriterionTarget : Prop :=
  ∀ (D : Set ℂ) (f : ℂ → ℂ), IsOpen D → IsConnected D →
    DifferentiableOn ℂ f D → (∀ r : ℕ, denseObstructionCollar D f r) →
    ∀ z ∈ D, differentialTranscendentalAt f z

/-- Euler differentiation uses the actual Fréchet derivative, applied to the
position vector in the space of two physical coupling coordinates. -/
def eulerDeriv (f : Coupling → ℂ) (K : Coupling) : ℂ := fderiv ℂ f K K

def radialTranscendentalAt (f : Coupling → ℂ) (q : Coupling) : Prop :=
  ∀ r : ℕ, ∀ P : MvPolynomial (Fin (r+3)) ℂ, P ≠ 0 →
    ¬ (∀ᶠ K in 𝓝 q, MvPolynomial.eval (Fin.cons K.1 (Fin.cons K.2
      (fun j : Fin (r+1) => (eulerDeriv^[j.val]) f K))) P = 0)

def radialDerivationTarget : Prop :=
  (∀ (D : Set Coupling) (f : Coupling → ℂ), IsOpen D → IsConnected D →
    DifferentiableOn ℂ f D → ∀ ratio : ℝ, 0 < ratio →
    (∃ t : ℂ, slice ratio t ∈ D ∧ differentialTranscendentalAt (f ∘ slice ratio) t) →
    ∀ q ∈ D, radialTranscendentalAt f q) ∧
    ∀ phase : Phase, ∀ q ∈ phaseDomain phase, radialTranscendentalAt (susceptibility phase) q

def transfer (swap : Bool) (K : Coupling) : Coupling := if swap then (K.2,K.1) else K
def edgeB (swap : Bool) (K : Coupling) : ℂ := T (transfer swap K)/S (transfer swap K)
def edgeH (swap negative : Bool) (K : Coupling) : ℂ :=
  A (transfer swap K)/S (transfer swap K) - (if negative then -1 else 1)*edgeB swap K

def regularFace (phase : Phase) (swap negative : Bool) : Set Coupling :=
  {K ∈ frontier (phaseDomain phase) | S (transfer swap K) ≠ 0 ∧ T (transfer swap K) ≠ 0 ∧
    (edgeB swap K).im ≠ 0 ∧ p K ^ 2 ≠ 1 ∧ (edgeH swap negative K).im = 0 ∧
    (edgeH swap negative K).re ∈ Ioo (-1) 1}

def selectedPhase (b : ℝ) : Prop :=
  ∃ p k : ℕ, p.Prime ∧ Odd p ∧ 0 < k ∧ 2*k < p ∧ b = Real.cos (2*Real.pi*k/p)

/-- A continuation is a holomorphic function on an unramified Riemann domain
over coupling space, with a path beginning in a chart of agreement. -/
def noUnramifiedExit (D : Set Coupling) (f : Coupling → ℂ) : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] (π : X → Coupling) (F : X → ℂ),
    (∀ x : X, ∃ e : OpenPartialHomeomorph X Coupling, x ∈ e.source ∧
      EqOn e π e.source ∧ DifferentiableOn ℂ (F ∘ e.symm) e.target) →
    ∀ γ : unitInterval → X, Continuous γ → π (γ 0) ∈ D →
      (F =ᶠ[𝓝 (γ 0)] (f ∘ π)) → ∀ t : unitInterval, π (γ t) ∈ D

def leadingPeriod {d : ℕ} (F : Collar.Family d) (η : Fin d → ℂ)
    (n : ℕ) (φ : ℝ) : ℂ :=
  let B := F.chart (Real.cos φ : ℂ) η
  let B' := if F.negativeEndpoint then -B else B
  let a := Negative.alpha n
  let k := ⌊a⌋₊
  let ν := (k : ℝ) + 1 - a
  let root := if Odd n then Complex.exp (Negative.chosenLog F.logSheet B / 2)
    else Complex.exp (Complex.log B'/2)
  ((2 : ℝ)^(1-a) : ℝ) * Complex.I ^ (1-(n : ℤ)^2) * (-1 : ℂ)^k * root *
    (Negative.factorialProduct n : ℂ) * ((n : ℝ)^(a-3/2) : ℝ) * (Real.Gamma ν : ℂ) /
      ((Real.pi^(((n:ℝ)-1)/2) : ℝ) * ((Real.sin φ)^(2*a) : ℝ) : ℂ)

/-- (1690–1709, 1742–1772), including compact uniformity and the parity
dependent square root. The odd negative family is quantified separately in
negativeIndicatorTarget with its own restricted-momentum series. -/
def positiveAndEvenPeriods : Prop :=
  ∀ (d : ℕ) (F : Collar.Family d), Collar.Admissible F →
    ∀ K : Set (Fin d → ℂ), IsCompact K → K ⊆ Collar.parameterSet F →
    ∀ p r : ℕ, p.Prime → Odd p → 0 < r → 2*r < p → ∀ odd : Bool,
    (F.negativeEndpoint = false ∨ odd = false) →
    let φ := 2*Real.pi*r/p
    let b := Real.cos φ
    b ∈ Icc F.a F.b →
    let n := if odd then p else 2*p
    let a := Negative.alpha n
    let k := ⌊a⌋₊
    let ν := (k : ℝ) + 1 - a
    (∀ η ∈ K, leadingPeriod F η n φ ≠ 0) ∧
    TendstoUniformlyOn (fun (ε : ℝ) η => let u := (ε : ℂ)*Complex.I
      u^(ν : ℂ) * iteratedDeriv k (fun h => Collar.coeff F n h η) ((b : ℂ)+u))
      (fun η => leadingPeriod F η n φ) (𝓝[>] (0:ℝ)) K ∧
    (∀ η ∈ K, ∀ m : ℕ, 0 < m → m < n → m%2=n%2 →
      Collar.upperLocalHolomorphic (fun h => Collar.coeff F m h η) b) ∧
    ∃ C > (0:ℝ), ∃ δ > (0:ℝ), ∀ η ∈ K, ∀ ε ∈ Ioo 0 δ,
      ‖iteratedDeriv k (fun h => Collar.mixedTail F (n+2) h η)
        ((b : ℂ)+(ε : ℂ)*Complex.I)‖ ≤ C

def jointBoundaryTarget : Prop :=
  (∀ phase : Phase, naturalBoundary (phaseDomain phase) (susceptibility phase) ∧
    noUnramifiedExit (phaseDomain phase) (susceptibility phase) ∧
    ∀ swap negative : Bool,
    let face := regularFace phase swap negative
    let selected := {K ∈ face | selectedPhase ((edgeH swap negative K).re)}
    face ⊆ closure selected ∧
    ∀ K ∈ selected, ∀ (c : ℂ → Coupling) (t : ℂ), c t = K → AnalyticAt ℂ c t →
      deriv (edgeH swap negative ∘ c) t ≠ 0 →
      ¬ Extends (c ⁻¹' phaseDomain phase) (susceptibility phase ∘ c) t) ∧
    positiveAndEvenPeriods ∧ Collar.noncollinearBudgetTarget ∧ Negative.negativeIndicatorTarget

end LinIsing.UISDC.Targets
