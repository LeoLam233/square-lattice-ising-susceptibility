import IsingCommon.UISDCLocalNegativeTargets
import IsingCommon.UISDCLocalBudget
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Data.Nat.Prime.Basic

/-! Explicit physical radial amplitudes, finite parts, and oriented upper-side
limits. The two independent prime-grid labels select the four-center family;
the separate primitive diagonal family has a different factor. -/

namespace LinIsing.UISDC.Radial
noncomputable section
open Set Filter Complex Angular
open scoped Topology BigOperators
open IsingManuscript.UISDC

/-- high = true is the odd (high-temperature) radial family. -/
structure PrimeFamily where
  high : Bool
  p : Nat
  a : Nat
  b : Nat

def angle (p a : Nat) : ℝ := 2*Real.pi*a/p

def Admissible (D : PrimeFamily) : Prop :=
  D.p.Prime ∧ 11 ≤ D.p ∧ 0 < D.a ∧ 2*D.a < D.p ∧ 0 < D.b ∧ 2*D.b < D.p ∧
  D.a ≠ D.b ∧
  ((angle D.p D.a < Real.pi/2 ∧ angle D.p D.b < Real.pi/2) ∨
    (D.high = true ∧ Real.pi/2 < angle D.p D.a ∧ Real.pi/2 < angle D.p D.b))

def particle (D : PrimeFamily) : Nat := if D.high then D.p else 2*D.p
def E (D : PrimeFamily) : ℝ := Real.cos (angle D.p D.a) + Real.cos (angle D.p D.b)
def theta (D : PrimeFamily) : ℝ := Real.arccos (E D/2)
def zeta (D : PrimeFamily) : ℂ := Complex.exp ((theta D : ℂ)*Complex.I)
def H (D : PrimeFamily) : ℝ :=
  E D * (1-Real.cos (angle D.p D.a)*Real.cos (angle D.p D.b))

def pFactor (high : Bool) (z : ℂ) : ℂ :=
  (if high then z else 1)*(1-(z^4)⁻¹)^(1/4 : ℂ)

def nAt (high : Bool) (m : Nat) : Nat := if high then 2*m+1 else 2*(m+1)

/-- The radial HT argument of the original function is 1/z; its angular
integral is in the exterior variable z. The LT argument is z itself. -/
def exteriorPhysical (high : Bool) (z : ℂ) : ℂ :=
  pFactor high z *
    ∑' m : Nat, signedIsotropicCoefficient (nAt high m) false (z+z⁻¹)

def g (D : PrimeFamily) (ε : ℝ) : ℂ :=
  exteriorPhysical D.high ((1+(ε:ℂ))*zeta D)

def firstChartAmplitude (D : PrimeFamily) : ℂ :=
  let n := particle D
  let a := Negative.alpha n
  let k := radialDerivativeOrder n
  let nu := (k : ℝ)+1-a
  (Complex.I^(n^2))⁻¹ * (-1:ℂ)^k * (Real.Gamma nu : ℂ) *
    (Negative.factorialProduct n : ℂ) * (((n:ℝ)^(a-3/2) : ℝ) : ℂ) *
    ((Real.sin (theta D)^(a-1) : ℝ) : ℂ) *
    Complex.exp (-(k:ℂ)*(theta D : ℂ)*Complex.I) /
    (((Real.pi ^ (((n:ℝ)-1)/2) : ℝ) : ℂ)*(-(Complex.I)*(H D : ℂ))^(a : ℂ))

def physicalAmplitude (D : PrimeFamily) : ℂ :=
  4*zeta D^(radialDerivativeOrder (particle D))*pFactor D.high (zeta D)*firstChartAmplitude D

def harmonic (k : Nat) : ℝ := ∑ j ∈ Finset.range k, 1/((j:ℝ)+1)

def taylorPart (b : Nat → ℂ) (k : Nat) (ε : ℝ) : ℂ :=
  ∑ j ∈ Finset.range k, b j/(j.factorial : ℂ)*(ε:ℂ)^j

def radialRemainder (f : ℝ → ℂ) (bound : ℝ → ℝ) : Prop :=
  Asymptotics.IsBigO (𝓝[>] (0 : ℝ)) f bound

def modulus (f : ℝ → ℂ) (w : ℝ → ℝ) : Prop :=
  ∃ C > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ r s : ℝ,
    0 < r → r < s → s < δ → ‖f s - f r‖ ≤ C*w (s-r)

def lowExpansion (D : PrimeFamily) : Prop :=
  let k := radialDerivativeOrder (particle D)
  let A := physicalAmplitude D
  let f := g D
  ∃ b : Nat → ℂ,
    radialRemainder (fun ε => iteratedDeriv k f ε-A/((Real.sqrt ε : ℝ):ℂ)) (fun _ => 1) ∧
    radialRemainder (fun ε => f ε - taylorPart b k ε -
      (Real.sqrt Real.pi : ℂ)*A/(Real.Gamma ((k:ℝ)+1/2) : ℂ) *
        ((ε^((k:ℝ)-1/2) : ℝ) : ℂ)) (fun ε => ε^k) ∧
    (∀ j < k, Tendsto (iteratedDeriv j f) (𝓝[>] (0:ℝ)) (𝓝 (b j))) ∧
    radialRemainder (fun ε => iteratedDeriv (k-1) f ε-b (k-1)-2*A*(Real.sqrt ε : ℂ)) id ∧
    modulus (iteratedDeriv (k-1) f) Real.sqrt ∧
    ∀ a : ℝ, 1/2 < a →
      ¬ radialRemainder (fun ε => iteratedDeriv (k-1) f ε-b (k-1)) (fun ε => ε^a)

def highExpansion (D : PrimeFamily) : Prop :=
  let k := radialDerivativeOrder (particle D)
  let A := physicalAmplitude D
  let f := g D
  ∃ b : Nat → ℂ,
    radialRemainder (fun ε => iteratedDeriv k f ε-A/(ε:ℂ))
      (fun ε => 1+|Real.log ε|) ∧
    radialRemainder (fun ε => f ε - taylorPart b k ε -
      A/((k-1).factorial : ℂ)*(ε:ℂ)^(k-1)*(Real.log ε : ℂ))
      (fun ε => ε^k * Real.log (Real.exp 1/ε)) ∧
    (∀ j < k-1, Tendsto (iteratedDeriv j f) (𝓝[>] (0:ℝ)) (𝓝 (b j))) ∧
    Tendsto (fun ε => iteratedDeriv (k-1) f ε-A*((Real.log ε+harmonic (k-1) : ℝ):ℂ))
      (𝓝[>] (0:ℝ)) (𝓝 (b (k-1))) ∧
    radialRemainder (fun ε => iteratedDeriv (k-2) f ε-b (k-2)-A*(ε:ℂ)*(Real.log ε:ℂ)) id ∧
    modulus (iteratedDeriv (k-2) f) (fun h => h*Real.log (Real.exp 1/h)) ∧
    (∀ a : ℝ, 0 < a → a < 1 → modulus (iteratedDeriv (k-2) f) (fun h => h^a)) ∧
    ¬ radialRemainder (fun ε => iteratedDeriv (k-2) f ε-b (k-2)) id

/-- UISDC.iso:new:radial:full, lines 1787–1797,1838–1855 and 1911–1950. -/
def sharpRadialTarget : Prop :=
  ∀ D : PrimeFamily, Admissible D →
    firstChartAmplitude D ≠ 0 ∧ physicalAmplitude D ≠ 0 ∧
      (if D.high then highExpansion D else lowExpansion D)

end
end LinIsing.UISDC.Radial
