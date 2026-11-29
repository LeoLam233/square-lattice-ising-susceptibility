import IsingCommon.UISDCPhysicalObjects
import IsingCommon.UISDCLocalIntegrals
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Topology.Covering.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Algebra.MvPolynomial.Eval

/-! Independent manuscript target types. No declaration in this module assumes
any of these propositions as a mathematical proof. -/
noncomputable section
namespace LinIsing.UISDC.Targets
open Filter MeasureTheory Set
open scoped Topology BigOperators
open Angular

/-- Complex-line submean inequality and proper compact sublevels, as at
436–446. A closed disk may have any center, complex direction and radius. -/
def Pseudoconvex (D : Set Coupling) : Prop :=
  ∃ u : Coupling → ℝ, ContinuousOn u D ∧
    (∀ K ∈ D, ∀ v : Coupling, ∀ r > (0:ℝ),
      (∀ ζ : ℂ, ‖ζ‖ ≤ r → K + ζ • v ∈ D) →
      u K ≤ (∫ θ in (0:ℝ)..(2*Real.pi),
        u (K + circleValue r θ • v))/(2*Real.pi)) ∧
    ∀ c : ℝ, IsCompact {K | K ∈ D ∧ u K ≤ c}

/-- Exact two-coupling components for both positive real regions. -/
def couplingDomainsTarget : Prop :=
  IsOpen domainH ∧ IsOpen domainL ∧
    (∀ (phase : Phase) (Kx Ky : ℝ), realPhase phase Kx Ky →
      phaseDomain phase = connectedComponentIn spectrumᶜ ((Kx : ℂ),(Ky : ℂ))) ∧
    ContractibleSpace ↥domainH ∧ ContractibleSpace ↥domainL ∧
    Pseudoconvex domainH ∧ Pseudoconvex domainL ∧
    (∀ K ∈ domainH, ‖p K‖ < 1) ∧ (∀ K ∈ domainL, 1 < ‖p K‖)

def mixedDerivative (a b : ℕ) (f : Coupling → ℂ) (K : Coupling) : ℂ :=
  iteratedDeriv a (fun x : ℂ => iteratedDeriv b (fun y : ℂ => f (x,y)) K.2) K.1

def absoluteSiteSum (K : Coupling) (N : ℕ) : Prop :=
  Summable (fun u : ℤ × ℤ => ‖doubleSiteAt K (circleRadius K) N u.1.natAbs u.2.natAbs‖)

/-- The finite square-box limit, original full-lattice sum, and normally
convergent derivative series all have their literal meanings, including on the axes. -/
def physicalFunctionsTarget : Prop :=
  ∀ phase : Phase,
    DifferentiableOn ℂ (susceptibility phase) (phaseDomain phase) ∧
    (∀ K ∈ phaseDomain phase, safeRadius K (circleRadius K) ∧
        ∀ k, absoluteSiteSum K (particleIndex phase k)) ∧
    (∀ a b : ℕ, ∀ L : Set Coupling, IsCompact L → L ⊆ phaseDomain phase →
      ∃ M : ℕ → ℝ, Summable M ∧ (∀ k, 0 ≤ M k) ∧
        (∀ k, ∀ K ∈ L, ‖mixedDerivative a b (globalParticle phase k) K‖ ≤ M k) ∧
        ∀ K ∈ L, HasSum (fun k => mixedDerivative a b (globalParticle phase k) K)
          (mixedDerivative a b (susceptibility phase) K)) ∧
    (∀ Kx Ky : ℝ, realPhase phase Kx Ky →
      (∀ x, Tendsto (finiteTwoSpin Kx Ky x) atTop (𝓝 (realTwoSpin Kx Ky x))) ∧
      (∀ k : ℕ, let K : Coupling := ((Kx : ℂ),(Ky : ℂ))
        let n := particleIndex phase k
        (p K)^((n : ℂ)/2) * fullSiteSum K n =
          coefficient n false (Complex.log (T K/S K))
            (fun q => (A K-T K*(Real.cos q:ℂ))/S K)) ∧
      Summable (fun x => |realConnected phase Kx Ky x|) ∧
      susceptibility phase ((Kx : ℂ),(Ky : ℂ)) =
        ((∑' x : ℤ × ℤ, realConnected phase Kx Ky x : ℝ) : ℂ))

def profileP (ratio a : ℝ) := Real.cosh a * Real.tanh (ratio*a)
def profileQ (ratio a : ℝ) := Real.cosh (ratio*a) * Real.tanh a

def sliceRegion : Phase → ℝ → Set ℂ
  | .high, ratio => {t | |t.im| < Real.pi/(2*max 1 ratio) ∧
      |t.re| < min (Function.invFun (profileP ratio) (Real.cos t.im))
        (Function.invFun (profileQ ratio) (Real.cos (ratio*t.im)))}
  | .low, ratio => {t | max (Function.invFun (profileP ratio) |Real.cos t.im|)
        (Function.invFun (profileQ ratio) |Real.cos (ratio*t.im)|) < t.re}

/-- Partial agreement on an accumulating component, the definition used by
the manuscripts for extension even at an exceptional frontier point. -/
def Extends {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (D : Set E) (f : E → ℂ) (q : E) : Prop :=
  ∃ U : Set E, IsOpen U ∧ q ∈ U ∧ ∃ g : E → ℂ, DifferentiableOn ℂ g U ∧
    ∃ v ∈ D ∩ U, q ∈ closure (connectedComponentIn (D ∩ U) v) ∧
      EqOn g f (connectedComponentIn (D ∩ U) v)

def naturalBoundary {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (D : Set E) (f : E → ℂ) : Prop :=
  ∀ q ∈ frontier D, ¬ Extends D f q

def fixedRatioTarget : Prop :=
  ∀ ratio : ℝ, 0 < ratio → ∀ phase : Phase,
    slice ratio ⁻¹' phaseDomain phase = sliceRegion phase ratio ∧
    DifferentiableOn ℂ (lineSusceptibility phase ratio) (sliceRegion phase ratio) ∧
    naturalBoundary (sliceRegion phase ratio) (lineSusceptibility phase ratio) ∧
    ∀ Jx : ℝ, 0 < Jx →
      DifferentiableOn ℂ (energySusceptibility phase ratio Jx) (sliceRegion phase ratio) ∧
      naturalBoundary (sliceRegion phase ratio) (energySusceptibility phase ratio Jx)

def disk : Set ℂ := {s | ‖s‖ < 1}
def exterior : Set ℂ := {s | 1 < ‖s‖}

def isoCoefficient (n : ℕ) (ζ : ℂ) := signedIsotropicCoefficient n false (ζ+ζ⁻¹)

def isoReduced : Phase → ℂ → ℂ
  | .high,s => if s=0 then susceptibility .high (0,0) else
      (1-s^4)^(1/4 : ℂ)/s * ∑' k : ℕ, isoCoefficient (2*k+1) s⁻¹
  | .low,s => (1-(s^4)⁻¹)^(1/4 : ℂ) * ∑' k : ℕ, isoCoefficient (2*k+2) s

/-- Integer deck translations on the physical t-cover. -/
def shift (k : ℤ) (t : ℂ) := t+2*(Real.pi:ℂ)*Complex.I*(k:ℂ)

def lowOnsite (t : ℂ) : ℂ :=
  let K := slice 1 t
  globalPrefix .low K * ∑' k : ℕ, p K ^ (k+1) *
    doubleSiteAt K (circleRadius K) (2*k+2) 0 0

def equalCouplingsTarget : Prop :=
  let H := sliceRegion .high 1
  let L := sliceRegion .low 1
  (∀ t, slice 1 t ∈ spectrum ↔ ‖Complex.sinh t‖=1) ∧
  Set.BijOn Complex.sinh H disk ∧ AnalyticOnNhd ℂ Complex.sinh H ∧
  (∃ inv : ℂ → ℂ, AnalyticOnNhd ℂ inv disk ∧ Set.MapsTo inv disk H ∧
    Set.LeftInvOn inv Complex.sinh H ∧ Set.RightInvOn inv Complex.sinh disk) ∧
  (∃ cover : L → exterior, (∀ t, (cover t : ℂ)=Complex.sinh (t:ℂ)) ∧
    IsCoveringMap cover ∧ Function.Surjective cover ∧ IsSimplyConnected L ∧
    (∀ k : ℤ, ∃ e : L ≃ₜ L, (∀ t, (e t : ℂ)=shift k (t:ℂ)) ∧ cover ∘ e=cover) ∧
    (∀ e : L ≃ₜ L, cover ∘ e=cover → ∃ k : ℤ, ∀ t, (e t : ℂ)=shift k (t:ℂ))) ∧
  (∀ phase : Phase, let D := if phase = .high then disk else exterior
    DifferentiableOn ℂ (isoReduced phase) D ∧ naturalBoundary D (isoReduced phase) ∧
    (∀ t ∈ sliceRegion phase 1, lineSusceptibility phase 1 t=isoReduced phase (Complex.sinh t)) ∧
    ∀ Jx : ℝ, 0 < Jx → ∀ t ∈ sliceRegion phase 1,
      energySusceptibility phase 1 Jx t=t/(2*(Jx:ℂ))*isoReduced phase (Complex.sinh t)) ∧
  isoReduced .high 0=1 ∧
  (∀ t ∈ L, lowOnsite t = 1-(1-((Complex.sinh t)^4)⁻¹)^(1/4:ℂ)) ∧
  (∀ K : ℝ, realPhase .low K K → realConnected .low K K (0,0) =
    1-(1-(Real.sinh (2*K)^4)⁻¹)^(1/4:ℝ))

/-- Clearing a common rational denominator gives exactly polynomials in z
and all jet coordinates, with no upper bound on order or degree. -/
def differentialTranscendentalAt (f : ℂ → ℂ) (q : ℂ) : Prop :=
  ∀ r : ℕ, ∀ P : MvPolynomial (Fin (r+2)) ℂ, P ≠ 0 →
    ¬ (∀ᶠ z in 𝓝 q, MvPolynomial.eval
      (Fin.cases z (fun j : Fin (r+1) => iteratedDeriv j.val f z)) P = 0)

def differentialTranscendenceTarget : Prop :=
  (∀ phase : Phase, ∀ s ∈ (if phase = .high then disk else exterior),
    differentialTranscendentalAt (isoReduced phase) s) ∧
  ∀ ratio : ℝ, 0 < ratio → ∀ phase : Phase, ∀ t ∈ sliceRegion phase ratio,
    differentialTranscendentalAt (lineSusceptibility phase ratio) t ∧
      ∀ Jx : ℝ, 0 < Jx → differentialTranscendentalAt (energySusceptibility phase ratio Jx) t

end LinIsing.UISDC.Targets
