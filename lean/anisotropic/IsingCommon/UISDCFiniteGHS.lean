import IsingCommon.UISDCFiniteIsing
import Mathlib.Analysis.Convex.Deriv

/-! Consequences of the published finite-volume GHS inequality, expressed
for the actual plus-boundary Ising Hamiltonian. The external input below is
only the finite three-spin connected-moment inequality. Covariance
monotonicity, finite uniform-field concavity, and their beta normalizations
are proved from that input and the exact Boltzmann differentiation theorem.

The manuscript cites Camia--Garban--Newman, Theorem 1.5, for arbitrary
nonnegative interactions and site fields. `FiniteIsingGHS` records its positive-boundary square-lattice
specialization; it is a proposition parameter, not an axiom or
an assumption of infinite-volume linear response.
-/

namespace BoundaryJets.Physical
noncomputable section
open Set
open scoped Topology BigOperators
open IsingBulk.Anisotropic.PhysicalField

def thirdCumulant {Ω : Type*} [Fintype Ω] (p A B C : Ω → ℝ) : ℝ :=
  covariance p (fun σ => A σ * B σ) C -
    covariance p A C * mean p B - mean p A * covariance p B C

theorem thirdCumulant_expanded {Ω : Type*} [Fintype Ω] (p A B C : Ω → ℝ) :
    thirdCumulant p A B C =
      mean p (fun σ => A σ * B σ * C σ) -
        mean p (fun σ => A σ * B σ) * mean p C -
        mean p (fun σ => A σ * C σ) * mean p B -
        mean p (fun σ => B σ * C σ) * mean p A +
        2 * mean p A * mean p B * mean p C := by
  unfold thirdCumulant covariance
  ring

theorem finite_mean_const_mul {Ω : Type*} [Fintype Ω] (p A : Ω → ℝ) (c : ℝ) :
    mean p (fun σ => c * A σ) = c * mean p A := by
  unfold mean
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  ring

theorem finite_covariance_const_mul_right {Ω : Type*} [Fintype Ω]
    (p A B : Ω → ℝ) (c : ℝ) :
    covariance p A (fun σ => c * B σ) = c * covariance p A B := by
  unfold covariance
  rw [show (fun σ => A σ * (c * B σ)) = (fun σ => c * (A σ * B σ)) by
    funext σ; ring, finite_mean_const_mul, finite_mean_const_mul]
  ring

theorem thirdCumulant_const_mul_right {Ω : Type*} [Fintype Ω]
    (p A B C : Ω → ℝ) (c : ℝ) :
    thirdCumulant p A B (fun σ => c * C σ) = c * thirdCumulant p A B C := by
  unfold thirdCumulant
  rw [finite_covariance_const_mul_right, finite_covariance_const_mul_right,
    finite_covariance_const_mul_right]
  ring

theorem thirdCumulant_sum_right {Ω ι : Type*} [Fintype Ω] [Fintype ι]
    (p A B : Ω → ℝ) (C : ι → Ω → ℝ) :
    thirdCumulant p A B (fun σ => ∑ i, C i σ) = ∑ i, thirdCumulant p A B (C i) := by
  simp only [thirdCumulant, covariance_sum, Finset.sum_mul, Finset.mul_sum,
    Finset.sum_sub_distrib]

theorem thirdCumulant_fieldObservable (V : Finset LatticeSite)
    (p A B : IsingConfiguration V → ℝ) (g : LatticeSite → ℝ) :
    thirdCumulant p A B (fieldObservable V g) =
      ∑ x : V, g x * thirdCumulant p A B (fun σ => plusSpin σ x) := by
  unfold fieldObservable
  rw [thirdCumulant_sum_right]
  simp only [thirdCumulant_const_mul_right]

theorem covariance_fieldObservable (V : Finset LatticeSite)
    (p A : IsingConfiguration V → ℝ) (g : LatticeSite → ℝ) :
    covariance p A (fieldObservable V g) =
      ∑ x : V, g x * covariance p A (fun σ => plusSpin σ x) := by
  unfold fieldObservable
  rw [covariance_sum]
  simp only [finite_covariance_const_mul_right]

theorem finite_ising_covariance_derivative (V : Finset LatticeSite) (β Jx Jy u : ℝ)
    (h g : LatticeSite → ℝ) (A B : IsingConfiguration V → ℝ) :
    HasDerivAt (fun s => isingCovariance V β Jx Jy (fun x => h x + s * g x) A B)
      (β * thirdCumulant (isingWeight V β Jx Jy (fun x => h x + u * g x))
        A B (fieldObservable V g)) u := by
  have hab := finite_ising_energy_field_response_at V β Jx Jy u h g (fun σ => A σ * B σ)
  have ha := finite_ising_energy_field_response_at V β Jx Jy u h g A
  have hb := finite_ising_energy_field_response_at V β Jx Jy u h g B
  convert hab.sub (ha.mul hb) using 1
  · rfl
  · unfold isingCovariance isingExpectation thirdCumulant
    ring

/-- Published finite GHS input for arbitrary nonnegative site fields, with
all expectations fixed to the literal Ising Boltzmann distribution. -/
def FiniteIsingGHS : Prop :=
  ∀ (V : Finset LatticeSite) (β Jx Jy : ℝ) (h : LatticeSite → ℝ),
    0 ≤ β → 0 ≤ Jx → 0 ≤ Jy → (∀ x, 0 ≤ h x) → ∀ x y z : LatticeSite,
      thirdCumulant (isingWeight V β Jx Jy h)
        (fun σ => plusSpin σ x) (fun σ => plusSpin σ y) (fun σ => plusSpin σ z) ≤ 0

/-- The finite two-spin Griffiths inequality, also bound to the actual
Hamiltonian and arbitrary nonnegative site fields. -/
def FiniteIsingGKS2 : Prop :=
  ∀ (V : Finset LatticeSite) (β Jx Jy : ℝ) (h : LatticeSite → ℝ),
    0 ≤ β → 0 ≤ Jx → 0 ≤ Jy → (∀ x, 0 ≤ h x) → ∀ x y : LatticeSite,
      0 ≤ isingCovariance V β Jx Jy h (fun σ => plusSpin σ x) (fun σ => plusSpin σ y)

theorem finite_ising_mean_monotone (hGKS : FiniteIsingGKS2)
    (V : Finset LatticeSite) {β Jx Jy : ℝ} (hβ : 0 ≤ β) (hJx : 0 ≤ Jx) (hJy : 0 ≤ Jy)
    (h g : LatticeSite → ℝ) (hh : ∀ x, 0 ≤ h x) (hg : ∀ x, 0 ≤ g x)
    (o : LatticeSite) :
    MonotoneOn (fun u => isingExpectation V β Jx Jy (fun x => h x + u * g x)
      (fun σ => plusSpin σ o)) (Ici 0) := by
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
  · intro u _
    exact (finite_ising_energy_field_response_at V β Jx Jy u h g
      (fun σ => plusSpin σ o)).continuousAt.continuousWithinAt
  · intro u _
    exact (finite_ising_energy_field_response_at V β Jx Jy u h g
      (fun σ => plusSpin σ o)).hasDerivWithinAt
  · intro u hu
    have hu0 : 0 ≤ u := interior_subset hu
    apply mul_nonneg hβ
    unfold isingCovariance
    rw [covariance_fieldObservable]
    apply Finset.sum_nonneg
    intro x _
    exact mul_nonneg (hg x) (hGKS V β Jx Jy (fun x => h x + u * g x) hβ hJx hJy
      (fun x => add_nonneg (hh x) (mul_nonneg hu0 (hg x))) o x)

theorem finite_ising_field_monotonicity (hGKS : FiniteIsingGKS2)
    (V : Finset LatticeSite) {β Jx Jy : ℝ} (hβ : 0 ≤ β) (hJx : 0 ≤ Jx) (hJy : 0 ≤ Jy)
    (h k : LatticeSite → ℝ) (hh : ∀ x, 0 ≤ h x) (hk : ∀ x, h x ≤ k x)
    (o : LatticeSite) :
    isingExpectation V β Jx Jy h (fun σ => plusSpin σ o) ≤
      isingExpectation V β Jx Jy k (fun σ => plusSpin σ o) := by
  have hm := finite_ising_mean_monotone hGKS V hβ hJx hJy h (fun x => k x - h x) hh
    (fun x => sub_nonneg.mpr (hk x)) o
  have he := hm (show (0 : ℝ) ∈ Ici 0 by simp) (show (1 : ℝ) ∈ Ici 0 by simp) zero_le_one
  simpa only [zero_mul, add_zero, one_mul, add_sub_cancel] using he

/-- Increasing any collection of nonnegative energy fields decreases the
two-spin covariance. The proof uses the literal finite GHS input above. -/
theorem finite_ising_covariance_antitone (hGHS : FiniteIsingGHS)
    (V : Finset LatticeSite) {β Jx Jy : ℝ} (hβ : 0 ≤ β) (hJx : 0 ≤ Jx) (hJy : 0 ≤ Jy)
    (h g : LatticeSite → ℝ) (hh : ∀ x, 0 ≤ h x) (hg : ∀ x, 0 ≤ g x)
    (x y : LatticeSite) :
    AntitoneOn (fun u => isingCovariance V β Jx Jy (fun z => h z + u * g z)
      (fun σ => plusSpin σ x) (fun σ => plusSpin σ y)) (Ici 0) := by
  apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
  · intro u _
    exact (finite_ising_covariance_derivative V β Jx Jy u h g
      (fun σ => plusSpin σ x) (fun σ => plusSpin σ y)).continuousAt.continuousWithinAt
  · intro u _
    exact (finite_ising_covariance_derivative V β Jx Jy u h g
      (fun σ => plusSpin σ x) (fun σ => plusSpin σ y)).hasDerivWithinAt
  · intro u hu
    have hu0 : 0 ≤ u := interior_subset hu
    apply mul_nonpos_of_nonneg_of_nonpos hβ
    rw [thirdCumulant_fieldObservable]
    apply Finset.sum_nonpos
    intro z _
    apply mul_nonpos_of_nonneg_of_nonpos (hg z)
    exact hGHS V β Jx Jy (fun z => h z + u * g z) hβ hJx hJy
      (fun z => add_nonneg (hh z) (mul_nonneg hu0 (hg z))) x y z

/-- Finite uniform-field concavity is produced from GHS at the actual
Hamiltonian; it is not included as a field of an abstract probability law. -/
theorem finite_ising_uniform_concave (hGHS : FiniteIsingGHS)
    (V : Finset LatticeSite) {β Jx Jy : ℝ} (hβ : 0 ≤ β) (hJx : 0 ≤ Jx) (hJy : 0 ≤ Jy)
    (h : LatticeSite → ℝ) (hh : ∀ x, 0 ≤ h x) (o : LatticeSite) :
    ConcaveOn ℝ (Ici 0)
      (fun u => isingExpectation V β Jx Jy (fun x => h x + u) (fun σ => plusSpin σ o)) := by
  have hresp (u : ℝ) : HasDerivAt
      (fun s => isingExpectation V β Jx Jy (fun x => h x + s) (fun σ => plusSpin σ o))
      (β * ∑ x : V, isingCovariance V β Jx Jy (fun x => h x + u)
        (fun σ => plusSpin σ o) (fun σ => plusSpin σ x)) u := by
    have he := finite_ising_energy_field_response_at V β Jx Jy u h (fun _ => 1)
      (fun σ => plusSpin σ o)
    have hf : fieldObservable V (fun _ => 1) = fun σ => ∑ x : V, plusSpin σ x := by
      funext σ
      simp only [fieldObservable, one_mul]
    rw [hf] at he
    simpa only [mul_one, isingCovariance, covariance_sum] using he
  apply AntitoneOn.concaveOn_of_deriv (convex_Ici 0)
    (fun u _ => (hresp u).continuousAt.continuousWithinAt)
    (fun u _ => (hresp u).differentiableAt.differentiableWithinAt)
  intro a ha b hb hab
  rw [(hresp a).deriv, (hresp b).deriv]
  apply mul_le_mul_of_nonneg_left _ hβ
  apply Finset.sum_le_sum
  intro x _
  have hc := finite_ising_covariance_antitone hGHS V hβ hJx hJy h (fun _ => 1) hh
    (fun _ => zero_le_one) o x
  simpa only [mul_one] using hc (interior_subset ha) (interior_subset hb) hab

theorem finite_ising_uniform_secant_bound (hGHS : FiniteIsingGHS)
    (V : Finset LatticeSite) {β Jx Jy : ℝ} (hβ : 0 ≤ β) (hJx : 0 ≤ Jx) (hJy : 0 ≤ Jy)
    (h : LatticeSite → ℝ) (hh : ∀ x, 0 ≤ h x) (o : LatticeSite)
    {u : ℝ} (hu : 0 < u) :
    isingExpectation V β Jx Jy (fun x => h x + u) (fun σ => plusSpin σ o) -
        isingExpectation V β Jx Jy h (fun σ => plusSpin σ o) ≤
      u * β * ∑ x : V, isingCovariance V β Jx Jy h
        (fun σ => plusSpin σ o) (fun σ => plusSpin σ x) := by
  have hs := (finite_ising_uniform_concave hGHS V hβ hJx hJy h hh o).slope_le_of_hasDerivAt
    (show (0 : ℝ) ∈ Ici 0 by simp) hu.le hu (finite_ising_uniform_response V β Jx Jy h o)
  simp only [slope_def_field, sub_zero, add_zero] at hs
  have he := (div_le_iff₀ hu).mp hs
  nlinarith

end
end BoundaryJets.Physical
