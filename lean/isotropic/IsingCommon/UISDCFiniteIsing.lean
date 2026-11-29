import IsingCommon.UISDCFiniteSpinLaw
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Fintype.Pi

/-! The actual finite square-lattice Ising model with plus boundary.

The fields here have energy units: the Boltzmann factor is `exp (-β H)`.
The finite-field fluctuation identity is proved for these normalized weights,
with arbitrary real couplings and site fields. Ferromagnetic inequalities and
infinite-volume limits are separate mathematical inputs; they are not hidden
inside an arbitrary finite probability distribution.
-/

namespace BoundaryJets.Physical
noncomputable section
open scoped BigOperators
open IsingBulk.Anisotropic.PhysicalField

abbrev LatticeSite := ℤ × ℤ
abbrev IsingConfiguration (V : Finset LatticeSite) := V → Bool

def squareBox (L : ℕ) : Finset LatticeSite :=
  (Finset.Icc (-(L : ℤ)) L).product (Finset.Icc (-(L : ℤ)) L)

def plusSpin {V : Finset LatticeSite} (σ : IsingConfiguration V) (x : LatticeSite) : ℝ :=
  if hx : x ∈ V then if σ ⟨x, hx⟩ then 1 else -1 else 1

/-- Each horizontal bond with at least one endpoint in the volume is counted
once, at its left endpoint. -/
def horizontalBondAnchors (V : Finset LatticeSite) : Finset LatticeSite :=
  V ∪ V.image (fun x => (x.1 - 1, x.2))

def verticalBondAnchors (V : Finset LatticeSite) : Finset LatticeSite :=
  V ∪ V.image (fun x => (x.1, x.2 - 1))

def fieldObservable (V : Finset LatticeSite) (g : LatticeSite → ℝ)
    (σ : IsingConfiguration V) : ℝ := ∑ x : V, g x * plusSpin σ x

/-- The anisotropic square-lattice Hamiltonian, including every interaction
with the exterior spins pinned to plus. No factor of beta is absorbed into
the energy field. -/
def isingHamiltonian (V : Finset LatticeSite) (Jx Jy : ℝ)
    (h : LatticeSite → ℝ) (σ : IsingConfiguration V) : ℝ :=
  -Jx * (∑ x ∈ horizontalBondAnchors V, plusSpin σ x * plusSpin σ (x.1 + 1, x.2)) -
    Jy * (∑ x ∈ verticalBondAnchors V, plusSpin σ x * plusSpin σ (x.1, x.2 + 1)) -
    fieldObservable V h σ

def isingPartition (V : Finset LatticeSite) (β Jx Jy : ℝ) (h : LatticeSite → ℝ) : ℝ :=
  ∑ σ : IsingConfiguration V, Real.exp (-β * isingHamiltonian V Jx Jy h σ)

def isingWeight (V : Finset LatticeSite) (β Jx Jy : ℝ) (h : LatticeSite → ℝ)
    (σ : IsingConfiguration V) : ℝ :=
  Real.exp (-β * isingHamiltonian V Jx Jy h σ) / isingPartition V β Jx Jy h

def isingExpectation (V : Finset LatticeSite) (β Jx Jy : ℝ) (h : LatticeSite → ℝ)
    (A : IsingConfiguration V → ℝ) : ℝ := mean (isingWeight V β Jx Jy h) A

def isingCovariance (V : Finset LatticeSite) (β Jx Jy : ℝ) (h : LatticeSite → ℝ)
    (A B : IsingConfiguration V → ℝ) : ℝ := covariance (isingWeight V β Jx Jy h) A B

theorem isingPartition_pos (V : Finset LatticeSite) (β Jx Jy : ℝ) (h : LatticeSite → ℝ) :
    0 < isingPartition V β Jx Jy h := by
  apply Finset.sum_pos'
  · intro σ _
    exact (Real.exp_pos _).le
  · exact ⟨(fun _ => true), Finset.mem_univ _, Real.exp_pos _⟩

theorem isingWeight_pos (V : Finset LatticeSite) (β Jx Jy : ℝ) (h : LatticeSite → ℝ)
    (σ : IsingConfiguration V) : 0 < isingWeight V β Jx Jy h σ :=
  div_pos (Real.exp_pos _) (isingPartition_pos V β Jx Jy h)

theorem isingWeight_normalized (V : Finset LatticeSite) (β Jx Jy : ℝ)
    (h : LatticeSite → ℝ) : ∑ σ, isingWeight V β Jx Jy h σ = 1 := by
  simp only [isingWeight, ← Finset.sum_div]
  exact div_self (isingPartition_pos V β Jx Jy h).ne'

theorem isingHamiltonian_add_field (V : Finset LatticeSite) (Jx Jy u : ℝ)
    (h g : LatticeSite → ℝ) (σ : IsingConfiguration V) :
    isingHamiltonian V Jx Jy (fun x => h x + u * g x) σ =
      isingHamiltonian V Jx Jy h σ - u * fieldObservable V g σ := by
  simp only [isingHamiltonian, fieldObservable, add_mul, Finset.sum_add_distrib,
    mul_assoc, Finset.mul_sum]
  ring

theorem isingBoltzmann_add_field (V : Finset LatticeSite) (β Jx Jy u : ℝ)
    (h g : LatticeSite → ℝ) (σ : IsingConfiguration V) :
    Real.exp (-β * isingHamiltonian V Jx Jy (fun x => h x + u * g x) σ) =
      Real.exp (-β * isingHamiltonian V Jx Jy h σ) *
        Real.exp ((β * fieldObservable V g σ) * u) := by
  rw [isingHamiltonian_add_field, ← Real.exp_add]
  congr 1
  ring

/-- The finite local change of measure is derived from the actual Hamiltonian. -/
theorem isingWeight_add_field (V : Finset LatticeSite) (β Jx Jy u : ℝ)
    (h g : LatticeSite → ℝ) (σ : IsingConfiguration V) :
    isingWeight V β Jx Jy (fun x => h x + u * g x) σ =
      isingWeight V β Jx Jy h σ * Real.exp ((β * fieldObservable V g σ) * u) /
        (∑ τ : IsingConfiguration V,
          isingWeight V β Jx Jy h τ * Real.exp ((β * fieldObservable V g τ) * u)) := by
  have hZ := (isingPartition_pos V β Jx Jy h).ne'
  have hZu := (isingPartition_pos V β Jx Jy (fun x => h x + u * g x)).ne'
  have hsum : (∑ τ : IsingConfiguration V,
      isingWeight V β Jx Jy h τ * Real.exp ((β * fieldObservable V g τ) * u)) =
        isingPartition V β Jx Jy (fun x => h x + u * g x) / isingPartition V β Jx Jy h := by
    simp only [isingWeight, div_mul_eq_mul_div, ← Finset.sum_div, isingPartition,
      isingBoltzmann_add_field]
  rw [hsum]
  unfold isingWeight
  rw [isingBoltzmann_add_field]
  field_simp

theorem isingExpectation_add_field (V : Finset LatticeSite) (β Jx Jy u : ℝ)
    (h g : LatticeSite → ℝ) (A : IsingConfiguration V → ℝ) :
    isingExpectation V β Jx Jy (fun x => h x + u * g x) A =
      tiltedMean β (isingWeight V β Jx Jy h) A (fieldObservable V g) u := by
  unfold isingExpectation mean tiltedMean
  simp_rw [isingWeight_add_field]
  simp only [div_mul_eq_mul_div, ← Finset.sum_div]
  congr 1
  apply Finset.sum_congr rfl
  intro σ _
  ring

/-- Differentiation with respect to an energy field produces the physical
factor beta. This is a theorem about the finite Ising Hamiltonian above. -/
theorem finite_ising_energy_field_response (V : Finset LatticeSite) (β Jx Jy : ℝ)
    (h g : LatticeSite → ℝ) (A : IsingConfiguration V → ℝ) :
    HasDerivAt (fun u => isingExpectation V β Jx Jy (fun x => h x + u * g x) A)
      (β * isingCovariance V β Jx Jy h A (fieldObservable V g)) 0 := by
  simp_rw [isingExpectation_add_field]
  exact tiltedMean_hasDerivAt_zero β (isingWeight V β Jx Jy h) A
    (fieldObservable V g) (isingWeight_normalized V β Jx Jy h)

theorem finite_ising_energy_field_response_at (V : Finset LatticeSite) (β Jx Jy u : ℝ)
    (h g : LatticeSite → ℝ) (A : IsingConfiguration V → ℝ) :
    HasDerivAt (fun s => isingExpectation V β Jx Jy (fun x => h x + s * g x) A)
      (β * isingCovariance V β Jx Jy (fun x => h x + u * g x) A (fieldObservable V g)) u := by
  have he := (finite_ising_energy_field_response V β Jx Jy
    (fun x => h x + u * g x) g A).comp_of_eq u
    ((hasDerivAt_id u).sub_const u) (sub_self u).symm
  convert he using 1
  · funext s
    congr 1
    funext x
    dsimp
    ring
  · ring

theorem finite_ising_uniform_response (V : Finset LatticeSite) (β Jx Jy : ℝ)
    (h : LatticeSite → ℝ) (o : LatticeSite) :
    HasDerivAt (fun u => isingExpectation V β Jx Jy (fun x => h x + u)
      (fun σ => plusSpin σ o))
      (β * ∑ x : V, isingCovariance V β Jx Jy h
        (fun σ => plusSpin σ o) (fun σ => plusSpin σ x)) 0 := by
  have he := finite_ising_energy_field_response V β Jx Jy h (fun _ => 1)
    (fun σ => plusSpin σ o)
  have hf : fieldObservable V (fun _ => 1) = fun σ => ∑ x : V, plusSpin σ x := by
    funext σ
    simp only [fieldObservable, one_mul]
  rw [hf] at he
  simpa only [mul_one, isingCovariance, covariance_sum] using he

theorem plusSpin_sq {V : Finset LatticeSite} (σ : IsingConfiguration V) (x : LatticeSite) :
    plusSpin σ x ^ 2 = 1 := by
  unfold plusSpin
  split_ifs <;> norm_num

theorem finite_ising_onsite_connected (V : Finset LatticeSite) (β Jx Jy : ℝ)
    (h : LatticeSite → ℝ) (o : LatticeSite) :
    isingCovariance V β Jx Jy h (fun σ => plusSpin σ o) (fun σ => plusSpin σ o) =
      1 - (isingExpectation V β Jx Jy h (fun σ => plusSpin σ o)) ^ 2 := by
  unfold isingCovariance covariance
  have hs : mean (isingWeight V β Jx Jy h) (fun σ => plusSpin σ o * plusSpin σ o) = 1 := by
    simp only [← sq, plusSpin_sq, mean, mul_one]
    exact isingWeight_normalized V β Jx Jy h
  rw [hs]
  simp only [isingExpectation, pow_two]

/-- A list of observed physical sites may contain repetitions; the marginal
automatically enforces equality of the repeated spin coordinates. -/
def observedIsingConfiguration {V : Finset LatticeSite} {n : ℕ}
    (sites : Fin (n + 1) → LatticeSite) (σ : IsingConfiguration V) : SpinConfig n :=
  fun i => if hi : sites i ∈ V then σ ⟨sites i, hi⟩ else true

theorem observed_spinValue {V : Finset LatticeSite} {n : ℕ}
    (sites : Fin (n + 1) → LatticeSite) (σ : IsingConfiguration V) (i : Fin (n + 1)) :
    spinValue (observedIsingConfiguration sites σ) i = plusSpin σ (sites i) := by
  unfold spinValue observedIsingConfiguration plusSpin
  split_ifs <;> simp_all

/-- This is a producer of the old finite-spin interface from literal plus
boundary Ising Boltzmann weights, rather than an abstract law parameter. -/
def isingMarginal (V : Finset LatticeSite) (β Jx Jy : ℝ) (h : LatticeSite → ℝ)
    {n : ℕ} (sites : Fin (n + 1) → LatticeSite) : FiniteSpinLaw n where
  weight ω := ∑ σ : IsingConfiguration V,
    if observedIsingConfiguration sites σ = ω then isingWeight V β Jx Jy h σ else 0
  nonneg ω := by
    apply Finset.sum_nonneg
    intro σ _
    split_ifs
    · exact (isingWeight_pos V β Jx Jy h σ).le
    · rfl
  normalized := by
    rw [Finset.sum_comm]
    simpa using isingWeight_normalized V β Jx Jy h

theorem isingMarginal_mean (V : Finset LatticeSite) (β Jx Jy : ℝ)
    (h : LatticeSite → ℝ) {n : ℕ} (sites : Fin (n + 1) → LatticeSite)
    (f : SpinConfig n → ℝ) :
    mean (isingMarginal V β Jx Jy h sites).weight f =
      isingExpectation V β Jx Jy h (fun σ => f (observedIsingConfiguration sites σ)) := by
  unfold mean isingMarginal isingExpectation
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro σ _
  simp [ite_mul]

theorem isingMarginal_center (V : Finset LatticeSite) (β Jx Jy : ℝ)
    (h : LatticeSite → ℝ) {n : ℕ} (sites : Fin (n + 1) → LatticeSite) :
    (isingMarginal V β Jx Jy h sites).centerMean =
      isingExpectation V β Jx Jy h (fun σ => plusSpin σ (sites 0)) := by
  unfold FiniteSpinLaw.centerMean
  rw [isingMarginal_mean]
  simp only [observed_spinValue]

theorem isingMarginal_covariance (V : Finset LatticeSite) (β Jx Jy : ℝ)
    (h : LatticeSite → ℝ) {n : ℕ} (sites : Fin (n + 1) → LatticeSite) (i : Fin n) :
    (isingMarginal V β Jx Jy h sites).siteCovariance i =
      isingCovariance V β Jx Jy h
        (fun σ => plusSpin σ (sites 0)) (fun σ => plusSpin σ (sites i.succ)) := by
  unfold FiniteSpinLaw.siteCovariance covariance
  simp_rw [isingMarginal_mean, observed_spinValue]
  rfl

end
end BoundaryJets.Physical
