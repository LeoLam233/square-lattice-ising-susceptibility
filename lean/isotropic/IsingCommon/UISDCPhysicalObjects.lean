import IsingCommon.UISDCGeometry
import IsingCommon.UISDCFiniteGHS
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Constructions.Pi

/-! The full-lattice continuation is represented throughout both domains by
the two *independent* circles, including at the decoupled axes. Section 4
proves equality with the evaluated total-momentum integral, on physical
rectangles first. The physical finite-volume spin distribution in this file
is the actual Boltzmann distribution in square plus-boundary boxes. -/
noncomputable section
namespace LinIsing.UISDC
open MeasureTheory Filter Set
open scoped Topology BigOperators

def dispersion (K : Coupling) (v w' : ℂ) : ℂ :=
  A K - S K * (v + v⁻¹)/2 - T K * (w' + w'⁻¹)/2

def safeRadius (K : Coupling) (r : ℝ) : Prop :=
  0 < r ∧ r < 1 ∧ ∀ v w' : ℂ, r ≤ ‖v‖ → ‖v‖ ≤ 1 → r ≤ ‖w'‖ → ‖w'‖ ≤ 1 →
    dispersion K v w' ≠ 0

def circleRadius (K : Coupling) : ℝ := by
  classical
  exact if h : ∃ r, safeRadius K r then h.choose else 1/2

def circleValue (r q : ℝ) : ℂ := (r : ℂ) * Complex.exp ((q : ℂ)*Complex.I)

def pairH (v w' : ℂ) : ℂ := (v-w')/(1-v*w')

def angularCube (N : ℕ) : Set (Fin N → ℝ) := Set.pi Set.univ (fun _ => Set.Ioc (-Real.pi) Real.pi)

def siteWeight (K : Coupling) (N a b : ℕ) (v w' : Fin N → ℂ) : ℂ :=
  (∏ i, ∏ j ∈ Finset.univ.filter (i < ·), pairH (v i) (v j)*pairH (w' i) (w' j)) *
    ∏ i, (v i)^a * (w' i)^b / dispersion K (v i) (w' i)

def doubleSiteAt (K : Coupling) (r : ℝ) (N a b : ℕ) : ℂ :=
  (∫ x in angularCube N, ∫ y in angularCube N,
    siteWeight K N a b (circleValue r ∘ x) (circleValue r ∘ y)) /
    ((N.factorial : ℂ) * (2*(Real.pi : ℂ))^(2*N))

def fullSiteSum (K : Coupling) (N : ℕ) : ℂ :=
  ∑' u : ℤ × ℤ, doubleSiteAt K (circleRadius K) N u.1.natAbs u.2.natAbs

inductive Phase | high | low deriving DecidableEq

def particleIndex : Phase → ℕ → ℕ
  | .high, k => 2*k+1
  | .low, k => 2*k+2

def phaseDomain : Phase → Set Coupling
  | .high => domainH
  | .low => domainL

def globalPrefix : Phase → Coupling → ℂ
  | .high, K => (1-p K ^ 2)^(1/4 : ℂ)
  | .low, K => (1-(p K^2)⁻¹)^(1/4 : ℂ)

def globalParticle (phase : Phase) (k : ℕ) (K : Coupling) : ℂ :=
  globalPrefix phase K * p K ^ (match phase with | .high => k | .low => k+1) *
    fullSiteSum K (particleIndex phase k)

def susceptibility (phase : Phase) (K : Coupling) : ℂ := ∑' k : ℕ, globalParticle phase k K

def lineSusceptibility (phase : Phase) (ratio : ℝ) (t : ℂ) : ℂ :=
  susceptibility phase (slice ratio t)

def energySusceptibility (phase : Phase) (ratio Jx : ℝ) (t : ℂ) : ℂ :=
  t/(2*(Jx:ℂ))*lineSusceptibility phase ratio t

open BoundaryJets.Physical

/-- Real couplings are dimensionless Kx,Ky, so β=1 can be used for a zero-field
correlation; the derivative with respect to an energy field uses its own β. -/
def finiteTwoSpin (Kx Ky : ℝ) (x : ℤ × ℤ) (L : ℕ) : ℝ :=
  isingExpectation (squareBox L) 1 Kx Ky (fun _ => 0)
    (fun σ => plusSpin σ (0,0) * plusSpin σ x)

def realTwoSpin (Kx Ky : ℝ) (x : ℤ × ℤ) : ℝ :=
  Filter.limUnder atTop (finiteTwoSpin Kx Ky x)

def realSquaredMagnetization : Phase → ℝ → ℝ
  | .high, _ => 0
  | .low, product => (1-(product ^ 2)⁻¹)^(1/4 : ℝ)

def realPhase (phase : Phase) (Kx Ky : ℝ) : Prop :=
  let product := Real.sinh (2*Kx) * Real.sinh (2*Ky)
  0 < Kx ∧ 0 < Ky ∧ match phase with
    | .high => 0 < product ∧ product < 1
    | .low => 1 < product

def realConnected (phase : Phase) (Kx Ky : ℝ) (x : ℤ × ℤ) : ℝ :=
  realTwoSpin Kx Ky x - realSquaredMagnetization phase (Real.sinh (2*Kx)*Real.sinh (2*Ky))

theorem finiteTwoSpin_origin (Kx Ky : ℝ) (L : ℕ) : finiteTwoSpin Kx Ky (0,0) L = 1 := by
  unfold finiteTwoSpin isingExpectation IsingBulk.Anisotropic.PhysicalField.mean
  simp only [← sq, plusSpin_sq, mul_one]
  exact isingWeight_normalized _ _ _ _ _

theorem realTwoSpin_origin (Kx Ky : ℝ) : realTwoSpin Kx Ky (0,0) = 1 := by
  unfold realTwoSpin
  have he : finiteTwoSpin Kx Ky (0,0) = (fun _ : ℕ => (1:ℝ)) :=
    funext (finiteTwoSpin_origin Kx Ky)
  rw [he]
  exact (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1)).limUnder_eq

theorem onsite_subtraction (phase : Phase) (Kx Ky : ℝ) :
    realConnected phase Kx Ky (0,0) =
      1-realSquaredMagnetization phase (Real.sinh (2*Kx)*Real.sinh (2*Ky)) := by
  rw [realConnected, realTwoSpin_origin]

end LinIsing.UISDC
