import IsingCommon.UISDCLocalRadialTargets

/-! Full closed collar statements for the two derivative budgets. All
coordinate derivatives act on the actual integrals. A trace must agree
on the entire interior side, including with the derivative of the sum. -/

namespace LinIsing.UISDC.Collar
noncomputable section
open Set Filter Complex Angular IsingManuscript.UISDC
open scoped Topology BigOperators

def strip (a b y : ℝ) : Set ℂ :=
  {z | z.re ∈ Icc a b ∧ z.im ∈ Icc 0 y}

def inside (a b y : ℝ) : Set ℂ := strip a b y ∩ {z | 0 < z.im}

def edgeModulus (n : Nat) (h : ℝ) : ℝ :=
  if Even n then Real.sqrt h else h*Real.log (Real.exp 1/h)

def modulusOn {α : Type*} (f : ℂ → α → ℂ) (E : Set ℂ) (K : Set α)
    (w : ℝ → ℝ) : Prop :=
  ∃ C > (0:ℝ), ∃ δ > (0:ℝ), ∀ η ∈ K, ∀ z ∈ E, ∀ z' ∈ E,
    z ≠ z' → dist z z' < δ → ‖f z η - f z' η‖ ≤ C*w (dist z z')

def uniformSeries {α : Type*} (u : Nat → α → ℂ) (s : α → ℂ) (K : Set α) : Prop :=
  (∀ z ∈ K, HasSum (fun N => u N z) (s z)) ∧
    TendstoUniformlyOn (fun m z => ∑ N ∈ Finset.range m, u N z) s atTop K

def keep (r : Option Bool) (n N : Nat) : Bool :=
  decide (n ≤ N) && match r with
    | none => true
    | some odd => decide ((N % 2 = 1) ↔ odd = true)

def tail {α : Type*} (r : Option Bool) (n : Nat) (f : Nat → α → ℂ) (z : α) : ℂ :=
  ∑' N : Nat, if keep r n N then f N z else 0

/-- The same derivative-extension witness supplies compact uniform summation
and the two-point continuity modulus on every smaller closed collar. -/
def isotropicBudgetTarget : Prop :=
  ∀ a b : ℝ, a ≤ b → ((0 < a ∧ b < 2) ∨ (-2 < a ∧ b < 0)) →
  ∀ n : Nat, 2 ≤ n → ∃ y > (0:ℝ), ∃ κ > (0:ℝ),
  ∀ (neg : Bool), ∃ D : Nat → Nat → ℂ → ℂ,
    (∀ j ≤ highestTailDerivative n, ∃ C > (0:ℝ), ∀ N ≥ n,
      ContinuousOn (D N j) (strip a b y) ∧
      EqOn (D N j) (iteratedDeriv j (signedIsotropicCoefficient N neg)) (inside a b y) ∧
      ∀ z ∈ strip a b y, ‖D N j z‖ ≤ C^N/(N.factorial : ℝ)*Real.exp (-κ*(N:ℝ)^2)) ∧
    ∀ r : Option Bool, ∃ S : Nat → ℂ → ℂ,
    (∀ j ≤ highestTailDerivative n, ContinuousOn (S j) (strip a b y) ∧
      EqOn (S j) (iteratedDeriv j (tail r n (fun N => signedIsotropicCoefficient N neg)))
        (inside a b y) ∧
      uniformSeries (fun N z => if keep r n N then D N j z else 0) (S j) (strip a b y)) ∧
    ∀ a' b' y' : ℝ, a < a' → a' ≤ b' → b' < b → 0 < y' → y' < y →
      modulusOn (fun z (_ : Unit) => S (highestTailDerivative n) z) (strip a' b' y')
        univ (edgeModulus n) ∧
      ∀ j < highestTailDerivative n, modulusOn (fun z (_ : Unit) => S j z)
        (strip a' b' y') univ id

structure Family (d : Nat) where
  a : ℝ
  b : ℝ
  center : Fin d → ℂ
  polyradius : Fin d → ℝ
  chart : ℂ → (Fin d → ℂ) → ℂ
  negativeEndpoint : Bool
  logSheet : ℤ

def parameterSet {d : Nat} (F : Family d) : Set (Fin d → ℂ) :=
  Set.pi univ (fun i => Metric.ball (F.center i) (F.polyradius i))

def realInterval (a b : ℝ) : Set ℂ := Complex.ofReal '' Icc a b

/-- A common *open neighborhood of the closed larger parameter set* is
required for each bounded joint chart. Both endpoint orientations occur. -/
def Admissible {d : Nat} (F : Family d) : Prop :=
  -1 < F.a ∧ F.a ≤ F.b ∧ F.b < 1 ∧ (∀ i, 0 < F.polyradius i) ∧
  (∃ U : Set (ℂ × (Fin d → ℂ)), IsOpen U ∧
    realInterval F.a F.b ×ˢ closure (parameterSet F) ⊆ U ∧
    DifferentiableOn ℂ (fun z : ℂ × (Fin d → ℂ) => F.chart z.1 z.2) U ∧
    ∃ C : ℝ, ∀ z ∈ U, ‖F.chart z.1 z.2‖ ≤ C) ∧
  ∃ β > (0:ℝ), ∀ b ∈ Icc F.a F.b, ∀ η ∈ parameterSet F,
    β ≤ (if F.negativeEndpoint then -1 else 1 : ℝ) * (F.chart (b:ℂ) η).im

def coeff {d : Nat} (F : Family d) (N : Nat) (z : ℂ) (η : Fin d → ℂ) : ℂ :=
  noncollinearCoefficient N z (F.chart z η) (Negative.chosenLog F.logSheet (F.chart z η))
    F.negativeEndpoint

def parameterDerivative {d : Nat} : List (Fin d) → ((Fin d → ℂ) → ℂ) → (Fin d → ℂ) → ℂ
  | [], f, η => f η
  | i :: I, f, η => deriv (fun z : ℂ => parameterDerivative I f (Function.update η i z)) (η i)

def mixedDerivative {d : Nat} (I : List (Fin d)) (j : Nat)
    (f : ℂ → (Fin d → ℂ) → ℂ) (z : ℂ) (η : Fin d → ℂ) : ℂ :=
  iteratedDeriv j (fun h => parameterDerivative I (f h) η) z

def physicalParity (m : Nat) : Option Bool := some (decide (m%2=1))

def mixedTail {d : Nat} (F : Family d) (n : Nat) (z : ℂ) (η : Fin d → ℂ) : ℂ :=
  tail (physicalParity n) n (fun N h => coeff F N h η) z

def exceptional (b : ℝ) (N : Nat) : Prop :=
  Complex.exp ((N:ℂ)*(Real.arccos b : ℂ)*Complex.I) = 1

def headAllowed (m : Nat) (b : ℝ) : Prop :=
  ∀ N : Nat, 0 < N → N ≤ m → N%2=m%2 → ¬exceptional b N

def upperLocalHolomorphic (f : ℂ → ℂ) (b : ℝ) : Prop :=
  ∃ U : Set ℂ, IsOpen U ∧ (b:ℂ) ∈ U ∧ ∃ g : ℂ → ℂ,
    DifferentiableOn ℂ g U ∧ EqOn g f (U ∩ {z : ℂ | 0 < z.im})

def noncollinearBudgetTarget : Prop :=
  ∀ (d : Nat) (F : Family d), Admissible F →
  ∀ K : Set (Fin d → ℂ), IsCompact K → K ⊆ parameterSet F →
  ∀ (m J : Nat), 2 ≤ m → 2*J < (m+2)^2-3 →
  ∃ y > (0:ℝ), ∃ κ > (0:ℝ), ∃ B > (0:ℝ),
  ∃ D S : List (Fin d) → Nat → Nat → ℂ × (Fin d → ℂ) → ℂ,
    (∀ I, ∃ C > (0:ℝ), ∀ N ≥ m+2, N%2=m%2 → ∀ j ≤ J,
      ContinuousOn (D I N j) (strip F.a F.b y ×ˢ K) ∧
      EqOn (D I N j) (fun z => mixedDerivative I j (coeff F N) z.1 z.2)
        (inside F.a F.b y ×ˢ K) ∧
      ∀ z ∈ strip F.a F.b y ×ˢ K, ‖D I N j z‖ ≤
        C*(N:ℝ)^J/(N.factorial : ℝ)*Real.exp (-κ*(N:ℝ)^2+B*N*Real.log (N+1))) ∧
    (∀ I j, j ≤ J →
      ContinuousOn (S I (m+2) j) (strip F.a F.b y ×ˢ K) ∧
      EqOn (S I (m+2) j) (fun z => mixedDerivative I j (mixedTail F (m+2)) z.1 z.2)
        (inside F.a F.b y ×ˢ K) ∧
      uniformSeries (fun N z => if keep (physicalParity m) (m+2) N then D I N j z else 0)
        (S I (m+2) j) (strip F.a F.b y ×ˢ K)) ∧
    (∀ N, 0 < N → N ≤ m → N%2=m%2 → ∀ η ∈ K, ∀ b ∈ Icc F.a F.b,
      (F.negativeEndpoint = true ∧ Odd N ∨ ¬exceptional b N) →
        upperLocalHolomorphic (fun z => coeff F N z η) b) ∧
    (∀ η ∈ K, ∀ j ≤ J, ∃ T : ℂ → ℂ,
      ContinuousOn T (strip F.a F.b y ∩ {z | headAllowed m z.re}) ∧
      EqOn T (iteratedDeriv j (fun z => mixedTail F (if m%2=1 then 1 else 2) z η))
        (inside F.a F.b y ∩ {z | headAllowed m z.re})) ∧
    (J = highestTailDerivative (m+2) → ∀ a' b' y' : ℝ, F.a < a' → a' ≤ b' →
      b' < F.b → 0 < y' → y' < y →
      modulusOn (fun z η => S [] (m+2) J (z,η)) (strip a' b' y') K (edgeModulus (m+2)) ∧
      ∀ j < J, modulusOn (fun z η => S [] (m+2) j (z,η)) (strip a' b' y') K id) ∧
    (F.negativeEndpoint = true → ∀ r : Nat, ∀ η ∈ K, ∃ T : ℂ → ℂ,
      ContinuousOn T (strip F.a F.b y) ∧
      EqOn T (iteratedDeriv r (fun z => mixedTail F 1 z η)) (inside F.a F.b y))

end
end LinIsing.UISDC.Collar
