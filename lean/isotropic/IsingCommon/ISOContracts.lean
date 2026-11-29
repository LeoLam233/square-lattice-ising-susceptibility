import IsingCommon.ISOObjects
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Algebra.MvPolynomial.Eval

/-! Named closed propositions for review against the manuscript. These specify
the intended producers; the definitions provide no proof of their propositions. -/
namespace LinIsing.ISO

noncomputable section
open Filter Set
open scoped Topology

/-- Compact graph K of the family of angular contours. In each fiber all
particles use the same contour and its single holomorphic root. U is the
common open neighborhood from line 142. The gap quantifier includes coincident points. -/
def PairBoundContract : Prop :=
  ∀ (P : Type) (_ : TopologicalSpace P) (K U : Set (P × ℂ))
    (E : P → ℂ) (u : P → ℂ → ℂ),
    IsCompact K → IsOpen U → K ⊆ U →
    ContinuousOn (fun v : P × ℂ => u v.1 v.2) U →
    (∀ p z, (p, z) ∈ U → AnalyticAt ℂ (u p) z ∧ solvesDispersion (E p - Complex.cos z) (u p z)) →
    ∀ d : ℝ, 0 < d →
    (∀ p z w, (p, z) ∈ K → (p, w) ∈ K → d ≤ ‖1 - u p z * u p w‖) →
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) p (q : Fin N → ℂ), (∀ i, (p, q i) ∈ K) →
      ‖actualPairs (fun i => u p (q i)) q‖ ≤ (C * ((N : ℝ) ^ (3/4 : ℝ)))^N

def openUpper : Set ℂ := {z | 0 < z.im}

def collar (a b H : ℝ) : Set ℂ := {z | z.re ∈ Icc a b ∧ z.im ∈ Icc 0 H}

/-- Derivatives at height zero are upper limits of the physical derivatives,
as in line 321. Away from the cut they are ordinary complex derivatives. -/
def siteJetValue (N A B j : ℕ) (x y : ℝ) (w : ℂ) : Prop :=
  let f : ℂ → ℂ := siteCoefficient N A (B : ℤ)
  if y = 0 then Tendsto (iteratedDeriv j f) (𝓝[openUpper] (x : ℂ)) (𝓝 w)
  else w = iteratedDeriv j f ((x : ℂ) + (y : ℂ)*Complex.I)

/-- The extension agrees throughout the upper part of the closed collar and
has the same unrestricted one-sided trace from the upper half-plane at each boundary point. -/
def continuousTailTrace (f : ℂ → ℂ) (a b H : ℝ) (j : ℕ) : Prop :=
  ∃ g : ℂ → ℂ, ContinuousOn g (collar a b H) ∧
    EqOn g (iteratedDeriv j f) (collar a b H ∩ openUpper) ∧
    ∀ x ∈ Icc a b, Tendsto (iteratedDeriv j f) (𝓝[openUpper] (x : ℂ)) (𝓝 (g (x : ℂ)))

def SiteTailContract : Prop :=
  ∀ a b : ℝ, 0 < a → a ≤ b → b < 2 → ∀ j : ℕ,
    ∃ H C : ℝ, 0 < H ∧ 0 < C ∧
    (∀ x ∈ Icc a b, ∀ y ∈ Icc 0 H, ∀ N A B : ℕ, 1 ≤ N → B ≤ A →
      ∃ w : ℂ, siteJetValue N A B j x y w ∧
        ‖w‖ ≤ C^N * (N : ℝ) ^ (3*(N : ℝ)/4) / (N.factorial : ℝ) *
          (1 + (A : ℝ)) ^ ((j : ℝ) - (N : ℝ)/2)) ∧
    (∀ (p : Phase) (σ : Sign) m, m ≤ j →
      continuousTailTrace (tailEnergy p σ (2*j+4)) a b H m)

def extendsThrough (D : Set ℂ) (f : ℂ → ℂ) (z : ℂ) : Prop :=
  ∃ g : ℂ → ℂ, AnalyticAt ℂ g z ∧ g =ᶠ[𝓝[D] z] f

def unitNaturalBoundary (D : Set ℂ) (f : ℂ → ℂ) : Prop :=
  ∀ z : ℂ, ‖z‖ = 1 → ¬ extendsThrough D f z

def ReducedBoundaryContract : Prop :=
  ∀ p : Phase, unitNaturalBoundary (complexDomain p) (reduced p)

def highBeta (J : ℝ) (s : ℂ) : ℂ :=
  Complex.log (s + (1 + s^2) ^ (2⁻¹ : ℂ)) / (2 * (J : ℂ))

/-- exp(2Jβ) on the LT square-root sheet fixed by s>1. Its local logarithms
give all branches of β continued from the exterior real temperature interval. -/
def lowExponential (s : ℂ) : ℂ :=
  s + s * (1 + s⁻¹^2) ^ (2⁻¹ : ℂ)

def exteriorBetaBranch (J : ℝ) (U : Set ℂ) (β : ℂ → ℂ) : Prop :=
  AnalyticOnNhd ℂ β U ∧ ∀ z ∈ U, Complex.exp (2 * (J : ℂ) * β z) = lowExponential z

def PhysicalBoundaryContract : Prop :=
  ∀ J : ℝ, 0 < J →
    unitNaturalBoundary (complexDomain .high) (fun s => highBeta J s * reduced .high s) ∧
    ∀ z : ℂ, ‖z‖ = 1 → ∀ r : ℝ, 0 < r → ∀ β : ℂ → ℂ,
      exteriorBetaBranch J (Metric.ball z r ∩ complexDomain .low) β →
      ¬ extendsThrough (complexDomain .low) (fun s => β s * reduced .low s) z

def jetArguments (r : ℕ) (f : ℂ → ℂ) (z : ℂ) : Fin (r+2) → ℂ :=
  Fin.cons z (fun i : Fin (r+1) => iteratedDeriv i.val f z)

/-- Polynomial in z and the jet, equivalent to rational coefficients after
taking a common nonzero denominator. The order r=0 is included. -/
def hasGermRelation (f : ℂ → ℂ) (z : ℂ) : Prop :=
  ∃ (r : ℕ) (P : MvPolynomial (Fin (r+2)) ℂ), P ≠ 0 ∧
    ∀ᶠ w in 𝓝 z, MvPolynomial.eval (jetArguments r f w) P = 0

def ReducedDTContract : Prop :=
  ∀ (p : Phase) (x : ℝ), x ∈ realInterval p → ¬ hasGermRelation (reduced p) x

/-- At a real temperature the physical branch of arsinh is positive real.
The displayed logarithm agrees on both positive real intervals. -/
def PhysicalDTContract : Prop :=
  ∀ (J : ℝ), 0 < J → ∀ (p : Phase) (x : ℝ), x ∈ realInterval p →
    ¬ hasGermRelation (fun s => highBeta J s * reduced p s) x

def normalizedSeries (p : Phase) (w : ℂ) : ℂ :=
  if w = 0 then 0 else fullEnergy p .plus ((2*w)⁻¹)

def SeriesDTContract : Prop :=
  ∀ p : Phase, ¬ hasGermRelation (normalizedSeries p) 0

def ReducedDomainsContract : Prop :=
  (∀ p : Phase, AnalyticOnNhd ℂ (reduced p) (complexDomain p)) ∧ reduced .high 0 = 1

def MainContract : Prop :=
  ReducedDomainsContract ∧ ReducedBoundaryContract ∧ PhysicalBoundaryContract ∧
    ReducedDTContract ∧ PhysicalDTContract

end
end LinIsing.ISO
