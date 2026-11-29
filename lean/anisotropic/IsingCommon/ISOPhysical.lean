import IsingCommon.ISOContracts
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Data.Int.Interval

/-! Explicit real statistical-mechanical objects and the papers' external inputs.
Finite boxes exhaust the square lattice with all-plus exterior spins. On the
high-temperature interval this represents the unique zero-field Gibbs state; on
the ordered interval it represents the plus state specified in the manuscript.
The response definition differentiates with respect to a field in energy units.
None of the site-sum, Fourier, or analytic conclusions is a field of an input. -/
namespace LinIsing.ISO

noncomputable section
open Filter Set MeasureTheory
open scoped Topology BigOperators

abbrev Site := ℤ × ℤ

def box (R : ℕ) : Finset Site :=
  Finset.Icc (-(R : ℤ)) R ×ˢ Finset.Icc (-(R : ℤ)) R

abbrev Spins (R : ℕ) := {z : Site // z ∈ box R} → Bool

def plusSpin {R : ℕ} (η : Spins R) (z : Site) : ℝ :=
  if h : z ∈ box R then if η ⟨z, h⟩ then 1 else -1 else 1

def rightNeighbor (z : Site) : Site := (z.1+1, z.2)

def upNeighbor (z : Site) : Site := (z.1, z.2+1)

def bondTerm {R : ℕ} (η : Spins R) (z w : Site) : ℝ :=
  if z ∈ box R ∨ w ∈ box R then plusSpin η z * plusSpin η w else 0

/-- Each undirected bond touching the finite box appears once. The anchor may
lie just outside the box so that its lower and left boundary bonds are included. -/
def bondSum {R : ℕ} (η : Spins R) : ℝ :=
  ∑ z ∈ box (R+1), (bondTerm η z (rightNeighbor z) + bondTerm η z (upNeighbor z))

def spinSum {R : ℕ} (η : Spins R) : ℝ := ∑ z ∈ box R, plusSpin η z

def gibbsMean (R : ℕ) (K field : ℝ) (O : Spins R → ℝ) : ℝ :=
  (∑ η : Spins R, O η * Real.exp (K * bondSum η + field * spinSum η)) /
    (∑ η : Spins R, Real.exp (K * bondSum η + field * spinSum η))

def reducedCoupling (s : ℝ) : ℝ := Real.arsinh s / 2

def realBeta (J s : ℝ) : ℝ := Real.arsinh s / (2*J)

def finitePair (s : ℝ) (z : Site) (R : ℕ) : ℝ :=
  gibbsMean R (reducedCoupling s) 0 (fun η => plusSpin η (0,0) * plusSpin η z)

def infinitePair (s : ℝ) (z : Site) : ℝ := limUnder atTop (finitePair s z)

def magnetizationSquared : Phase → ℝ → ℝ
  | .high, _ => 0
  | .low, s => (1 - s⁻¹ ^ 4) ^ (1/4 : ℝ)

def realConnected (p : Phase) (s : ℝ) (z : Site) : ℝ :=
  infinitePair s z - magnetizationSquared p s

def realSusceptibility (p : Phase) (s : ℝ) : ℝ := ∑' z : Site, realConnected p s z

def finiteMagnetization (J s H : ℝ) (R : ℕ) : ℝ :=
  gibbsMean R (reducedCoupling s) (realBeta J s * H) (fun η => plusSpin η (0,0))

def infiniteMagnetization (J s H : ℝ) : ℝ := limUnder atTop (finiteMagnetization J s H)

def realFieldResponse (p : Phase) (J s : ℝ) : ℝ :=
  match p with
  | .high => deriv (infiniteMagnetization J s) 0
  | .low => derivWithin (infiniteMagnetization J s) (Ici 0) 0

/-- Published site input in the original real cosine representation. The complex
powers of the physical roots and the canceled pair encode equation (2)'s
dispersion and normalization; the angular Fourier-to-cosine step is internal. -/
def cosineSite (N A : ℕ) (B : ℤ) (E : ℂ) : ℂ :=
  ((N.factorial : ℂ) * (2 * (Real.pi : ℂ))^N)⁻¹ *
    ∫ q in angularCube N,
      actualPairs (fun i => angleRoot E (q i)) (fun i => (q i : ℂ)) *
      Real.cos ((B : ℝ) * ∑ i, q i) *
      ∏ i, (angleRoot E (q i))^A * oneBody (angleRoot E (q i))

/-- ONGP (3.13), (3.17)–(3.20), (4.1)–(4.2); also Palmer–Tracy
Theorem 5.0 in ordered parity. The displayed limit explicitly determines
which real correlation is identified. -/
def PublishedSiteExpansion : Prop :=
  ∀ (p : Phase) (s : ℝ), s ∈ realInterval p → ∀ z : Site,
    ∃ c : ℝ, Tendsto (finitePair s z) atTop (𝓝 c) ∧
      HasSum (fun m : ℕ => prefactor p (s : ℂ) *
        cosineSite (particleNumber p m) z.1.natAbs z.2 (energy (s : ℂ)))
        ((c - magnetizationSquared p s : ℝ) : ℂ)

/-- ONGP (1.7)–(1.10) in the short manuscript; the low-temperature response is
one-sided in the plus state. The all-lattice sum remains on the physical side.
The long manuscript separately undertakes its field-response proof. -/
def PublishedEnergyResponse : Prop :=
  ∀ (J : ℝ), 0 < J → ∀ (p : Phase) (s : ℝ), s ∈ realInterval p →
    (match p with
    | .high => (∀ᶠ H in 𝓝 (0 : ℝ), ∃ m : ℝ, Tendsto (finiteMagnetization J s H) atTop (𝓝 m)) ∧
      HasDerivAt (infiniteMagnetization J s) (realBeta J s * realSusceptibility p s) 0
    | .low => (∀ᶠ H in 𝓝[Ici (0 : ℝ)] 0, ∃ m : ℝ, Tendsto (finiteMagnetization J s H) atTop (𝓝 m)) ∧
      HasDerivWithinAt (infiniteMagnetization J s) (realBeta J s * realSusceptibility p s)
          (Ici 0) 0)

/-- Raw infinite-volume site data from the published input appear with the
correct connected subtraction by identifying the actual limit. -/
theorem physical_cosine_site_input (hpub : PublishedSiteExpansion) (p : Phase) (s : ℝ)
    (hs : s ∈ realInterval p) (z : Site) :
    HasSum (fun m : ℕ => prefactor p (s : ℂ) *
        cosineSite (particleNumber p m) z.1.natAbs z.2 (energy (s : ℂ)))
        ((realConnected p s z : ℝ) : ℂ) := by
  obtain ⟨c, hl, hsum⟩ := hpub p s hs z
  simpa only [realConnected, infinitePair, hl.limUnder_eq] using hsum

def ReducedIdentificationContract : Prop :=
  PublishedSiteExpansion → ∀ (p : Phase) (s : ℝ), s ∈ realInterval p →
    Summable (realConnected p s) ∧ (realSusceptibility p s : ℂ) = reduced p (s : ℂ)

def FieldIdentificationContract : Prop :=
  PublishedSiteExpansion → PublishedEnergyResponse → ∀ (J : ℝ), 0 < J →
    ∀ (p : Phase) (s : ℝ), s ∈ realInterval p →
    (realFieldResponse p J s : ℂ) = highBeta J (s : ℂ) * reduced p (s : ℂ)

def PhysicalMainContract : Prop :=
  ReducedIdentificationContract ∧ FieldIdentificationContract ∧ MainContract

def SeriesGermContract : Prop :=
  ∀ p : Phase, AnalyticAt ℂ (normalizedSeries p) 0 ∧
    (∀ᶠ w in 𝓝[≠] (0 : ℂ), normalizedSeries p w = fullEnergy p .plus ((2*w)⁻¹)) ∧
    ¬ hasGermRelation (normalizedSeries p) 0

end
end LinIsing.ISO
