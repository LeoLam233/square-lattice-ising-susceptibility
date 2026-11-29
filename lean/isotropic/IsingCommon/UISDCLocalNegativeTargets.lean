import IsingCommon.UISDCLocalIntegrals
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Topology.Connected.LocallyConnected

/-!
Closed target statements for the exact negative-edge indicator and its
specified dominant sequence. No target proposition is assumed by any
production theorem. The same chosen logarithm enters the physical
coefficients and the complex model, including its sign.
-/

namespace LinIsing.UISDC.Negative
noncomputable section
open Set Filter Complex Angular
open scoped Topology BigOperators

structure Family (d : Nat) where
  denominator : Nat
  numerator : Nat
  center : Fin d → ℂ
  polyradius : Fin d → ℝ
  radius : ℝ
  chart : ℂ → (Fin d → ℂ) → ℂ
  logSheet : ℤ

def parameterSet {d : Nat} (D : Family d) : Set (Fin d → ℂ) :=
  Set.pi Set.univ (fun i => Metric.ball (D.center i) (D.polyradius i))

def phase {d : Nat} (D : Family d) : ℝ :=
  2*Real.pi*D.numerator/D.denominator

/-- The phase is in (0,π), has a reduced odd denominator, and the
bounded joint chart on the larger common product neighborhood has
the prescribed strict imaginary margin at its boundary center. -/
def Admissible {d : Nat} (D : Family d) : Prop :=
  3 ≤ D.denominator ∧ Odd D.denominator ∧ 0 < D.numerator ∧
  2*D.numerator < D.denominator ∧ Nat.Coprime D.numerator D.denominator ∧
  0 < D.radius ∧ (∀ i, 0 < D.polyradius i) ∧
  DifferentiableOn ℂ (fun z : ℂ × (Fin d → ℂ) => D.chart z.1 z.2)
    ((Metric.ball 0 D.radius) ×ˢ parameterSet D) ∧
  (∃ C : ℝ, ∀ t ∈ Metric.ball (0 : ℂ) D.radius, ∀ η ∈ parameterSet D,
    ‖D.chart t η‖ ≤ C) ∧
  (∃ β : ℝ, 0 < β ∧ ∀ η ∈ parameterSet D, (D.chart 0 η).im ≤ -β)

def chosenLog (sheet : ℤ) (z : ℂ) : ℂ :=
  Complex.log z + (sheet : ℂ)*(2*(Real.pi : ℂ)*Complex.I)

def full {d : Nat} (D : Family d) (η : Fin d → ℂ) : ℂ → ℂ :=
  negativeComplete (phase D) (fun t => D.chart t η)
    (fun t => chosenLog D.logSheet (D.chart t η))

def inwardDomain {d : Nat} (D : Family d) (η : Fin d → ℂ) (r : ℝ) : Set ℂ :=
  {t | ‖t‖ < r ∧ 0 < (D.chart t η*t).im}

def jetAtRadius {d : Nat} (D : Family d) (η : Fin d → ℂ) (j : Nat) (ε : ℝ) : ℂ :=
  iteratedDeriv j (full D η) (-(ε : ℂ)) / (j.factorial : ℂ)

def boundaryJet {d : Nat} (D : Family d) (η : Fin d → ℂ) (j : Nat) : ℂ :=
  Filter.limUnder (𝓝[>] (0 : ℝ)) (jetAtRadius D η j)

def weight (j : Nat) : ℝ := Real.log j / j

def indicator (a : Nat → ℂ) : ℝ :=
  Filter.limsup (fun j => weight j * ‖a j‖ ^ (1 / (j : ℝ))) atTop

def indicatorConstant : ℝ := 4/(Real.exp 1*Real.pi^2)

def upperLogScale (j : Nat) : ℝ :=
  (j : ℝ)*(Real.log j - Real.log (Real.log j) + Real.log (4/Real.pi^2) - 1)

def ExtendsOnComponent (f : ℂ → ℂ) (D : Set ℂ) (p : ℂ) : Prop :=
  ∃ U : Set ℂ, IsOpen U ∧ p ∈ U ∧ ∃ g : ℂ → ℂ, DifferentiableOn ℂ g U ∧
    ∃ z ∈ D ∩ U, p ∈ closure (connectedComponentIn (D ∩ U) z) ∧
      EqOn g f (connectedComponentIn (D ∩ U) z)

def alpha (n : Nat) : ℝ := ((n : ℝ)^2-1)/2
def tau (n : Nat) : ℝ := 1-Real.cos (Real.pi/n)
def factorialProduct (n : Nat) : ℝ :=
  ∏ i ∈ Finset.range n, (i.factorial : ℝ)/(2:ℝ)^i

def modelH {d : Nat} (D : Family d) (η : Fin d → ℂ) (n : Nat) : ℂ :=
  (Real.cos (Real.pi/n) : ℂ) -
    D.chart (tau n : ℂ) η * (Real.cos (phase D) : ℂ) /
      (Real.sin (phase D) : ℂ)^2 * (Real.sin (Real.pi/n) : ℂ)^2

/-- Equation (2517–2522), using positive real powers for the positive
real factors and the same analytic logarithm of B as the integrand. -/
def model {d : Nat} (D : Family d) (η : Fin d → ℂ) (n j : Nat) : ℂ :=
  -(((2 : ℝ) ^ (2-alpha n) : ℝ) : ℂ) *
    Complex.exp (((alpha n-1/2 : ℝ) : ℂ)*chosenLog D.logSheet (D.chart (tau n : ℂ) η)) *
    (factorialProduct n : ℂ) * (((n : ℝ)^(alpha n-3/2) : ℝ) : ℂ) /
    (((Real.pi ^ (((n:ℝ)-1)/2) : ℝ) : ℂ) *
      ((Real.sin (phase D) ^ (2*alpha n) : ℝ) : ℂ)) *
    (modelH D η n)^((-(alpha n)) : ℂ) *
    (((tau n)^(alpha n-(j : ℝ)-1) : ℝ) : ℂ) *
    ((Real.Gamma ((j : ℝ)+1-alpha n) / Real.Gamma ((j : ℝ)+1) : ℝ) : ℂ)

def centerConstant {d : Nat} (D : Family d) (η : Fin d → ℂ) : ℝ :=
  -3/4-3/2*Real.log 2+Real.log Real.pi+Real.log ‖D.chart 0 η‖/2-
    Real.log (Real.sin (phase D))

def resonantParticle (p k : Nat) : Nat := p*(2*k+1)

def slope (c : ℝ) (n : Nat) (j : ℝ) : ℝ :=
  2*j/n - (n : ℝ)*Real.log (j-alpha n) + 2*c*n

def middle (η : ℝ) (n j : Nat) : Prop :=
  η*((j:ℝ)/Real.log j) ≤ (n : ℝ)^2 ∧ (n:ℝ)^2 ≤ ((j:ℝ)/Real.log j)/η

def logModel {d : Nat} (D : Family d) (η : Fin d → ℂ) (n j : Nat) : ℝ :=
  Real.log ‖model D η n j‖

def otherMiddleMass {d : Nat} (D : Family d) (η : Fin d → ℂ) (δ : ℝ)
    (n j : Nat) : ℝ := by
  classical
  exact ∑' i : Nat, if i ≠ n ∧ Odd i ∧ D.denominator ∣ i ∧ middle δ i j
    then ‖model D η i j‖ else 0

/-- The **one** index map J must satisfy each clause. The input k enumerates
every odd multiple of the specified denominator, in increasing order. -/
def SameSequence {d : Nat} (D : Family d) (η : Fin d → ℂ) : Prop :=
  let n := resonantParticle D.denominator
  let c := centerConstant D η
  ∃ J : Nat → Nat, ∃ jReal : Nat → ℝ, ∃ δ : ℝ,
    0 < δ ∧ δ < 1/8 ∧ Tendsto J atTop atTop ∧
    (∀ᶠ k in atTop, slope c (n k) (jReal k) = 0 ∧
      |(J k : ℝ)-jReal k| ≤ 1/2 ∧ middle δ (n k) (J k)) ∧
    Tendsto (fun k => (J k : ℝ)/(n k : ℝ)^2-Real.log (n k)-
      Real.log (Real.log (n k))/2+c) atTop (𝓝 0) ∧
    (∃ a > (0 : ℝ), ∃ C : ℝ, ∀ᶠ k in atTop, ∀ m : Nat,
      Odd m → D.denominator ∣ m → middle δ m (J k) →
      logModel D η m (J k)-logModel D η (n k) (J k) ≤
        -a*((m:ℝ)-(n k:ℝ))^2*Real.log (J k)+C*|(m:ℝ)-(n k:ℝ)|) ∧
    Tendsto (fun k => otherMiddleMass D η δ (n k) (J k) / ‖model D η (n k) (J k)‖)
      atTop (𝓝 0) ∧
    Tendsto (fun k => boundaryJet D η (J k)/model D η (n k) (J k)) atTop (𝓝 1) ∧
    Tendsto (fun k => weight (J k) * ‖boundaryJet D η (J k)‖^(1/(J k : ℝ)))
      atTop (𝓝 indicatorConstant)

/-- Calibration target for UISDC.same-sequence, lines 2568–2627. -/
def sameSequenceTarget : Prop :=
  ∀ (d : Nat) (D : Family d), Admissible D →
    ∀ η ∈ parameterSet D,
      (∀ j, Tendsto (jetAtRadius D η j) (𝓝[>] (0 : ℝ)) (𝓝 (boundaryJet D η j))) ∧
      SameSequence D η

/-- Calibration target for UISDC.neg:new:indicator, lines 2124–2176.
The compact common error precedes the family-member quantifier. -/
def negativeIndicatorTarget : Prop :=
  ∀ (d : Nat) (D : Family d), Admissible D →
    ∀ K : Set (Fin d → ℂ), IsCompact K → K ⊆ parameterSet D →
    (∃ r : ℝ, 0 < r ∧ r ≤ D.radius ∧ ∀ η ∈ K,
      DifferentiableOn ℂ (full D η) (inwardDomain D η r) ∧
      (∀ t ∈ inwardDomain D η r, Summable (fun m : Nat =>
        ‖negativeCoefficient (2*m+1) (phase D) (fun z => D.chart z η)
          (fun z => chosenLog D.logSheet (D.chart z η)) t‖)) ∧
      (∀ᶠ (ε : ℝ) in 𝓝[>] (0 : ℝ), -(ε : ℂ) ∈ inwardDomain D η r) ∧
      (∀ j, Tendsto (jetAtRadius D η j) (𝓝[>] (0 : ℝ)) (𝓝 (boundaryJet D η j))) ∧
      ¬ ExtendsOnComponent (full D η) (inwardDomain D η r) 0) ∧
    (∀ ε > (0 : ℝ), ∀ᶠ j in atTop, ∀ η ∈ K,
      ‖boundaryJet D η j‖ ≤ Real.exp (upperLogScale j + ε*(j : ℝ))) ∧
    ∀ η ∈ K, indicator (boundaryJet D η) = indicatorConstant ∧ SameSequence D η

end
end LinIsing.UISDC.Negative
