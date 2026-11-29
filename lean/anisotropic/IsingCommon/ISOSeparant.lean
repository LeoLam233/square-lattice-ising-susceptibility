import IsingCommon.ISOPhysical
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Degrees

/-! Source 489–517. The independent variable is z=E in the bare particle sum
and z=s for the two susceptibilities. Boundary limits of the separant are
taken in the E-plane through the entire upper half-neighborhood. -/
namespace LinIsing.ISO

noncomputable section
open Filter Set
open scoped Topology

inductive Observable where
  | particles
  | reduced
  | physical

def susceptibilityGerm (p : Phase) (J : ℝ) : Observable → (ℂ → ℂ)
  | .particles => fullEnergy p .plus
  | .reduced => reduced p
  | .physical => fun s => highBeta J s * reduced p s

def initialCoordinate (x : ℝ) : Observable → ℂ
  | .particles => energy x
  | .reduced | .physical => x

def temperatureChart (p : Phase) (E : ℂ) : ℂ :=
  match p with
  | .high => diskRoot (E/2)
  | .low => (diskRoot (E/2))⁻¹

def collarCoordinate (p : Phase) : Observable → (ℂ → ℂ)
  | .particles => id
  | .reduced | .physical => temperatureChart p

def polynomialHolds (z₀ : ℂ) (f : ℂ → ℂ) {r : ℕ} (P : MvPolynomial (Fin (r+2)) ℂ) : Prop :=
  ∀ᶠ z in 𝓝 z₀, MvPolynomial.eval (jetArguments r f z) P = 0

def leastRelation (z₀ : ℂ) (f : ℂ → ℂ) (r : ℕ) (P : MvPolynomial (Fin (r+2)) ℂ) : Prop :=
  P ≠ 0 ∧ polynomialHolds z₀ f P ∧
  (∀ m < r, ∀ Q : MvPolynomial (Fin (m+2)) ℂ, Q ≠ 0 → ¬ polynomialHolds z₀ f Q) ∧
  (∀ Q : MvPolynomial (Fin (r+2)) ℂ, Q ≠ 0 →
    Q.degreeOf (Fin.last (r+1)) < P.degreeOf (Fin.last (r+1)) → ¬ polynomialHolds z₀ f Q)

def separantValue (r : ℕ) (P : MvPolynomial (Fin (r+2)) ℂ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  MvPolynomial.eval (jetArguments r f z) (MvPolynomial.pderiv (Fin.last (r+1)) P)

/-- All collision energies use the positive sign on the positive slit in this step.
Every subinterval must still contain one for which the *first* order exceeds r. -/
def denseHighOrderEnergies (p : Phase) (r : ℕ) (a b : ℝ) : Prop :=
  ∀ l u : ℝ, a ≤ l → l < u → u ≤ b →
    ∃ x ∈ Ioo l u, admittedGridEnergy p .plus x ∧
      ∃ n, leastResonantOrder p .plus x n ∧ r < criticalOrder n

/-- Formula (9) in the proof: ∂^(k−r) of the original relation is the
same separant times Y^(k), plus a polynomial using only z and jets through k−1.
For every relevant collision there is one ray on which both the kth divergence
and bounded polynomial remainder hold. -/
def prolongationOnCollar (p : Phase) (o : Observable) (J a b : ℝ) (r : ℕ)
    (P : MvPolynomial (Fin (r+2)) ℂ) : Prop :=
  let Y := susceptibilityGerm p J o
  let z := collarCoordinate p o
  let S := separantValue r P Y
  ∀ k : ℕ, r < k → ∃ R : MvPolynomial (Fin ((k-1)+2)) ℂ,
    (∀ x ∈ Ioo a b, ∀ᶠ E in 𝓝[openUpper] (x : ℂ),
      S (z E) * iteratedDeriv k Y (z E) +
        MvPolynomial.eval (jetArguments (k-1) Y (z E)) R = 0) ∧
    (∀ x ∈ Ioo a b, admittedGridEnergy p .plus x → ∀ n,
      leastResonantOrder p .plus x n → k = criticalOrder n →
      ∃ ε : ℝ, 0 < ε ∧
        Tendsto (fun t : ℝ => ‖iteratedDeriv k Y (z (ray x ε t))‖) (𝓝[>] 0) atTop ∧
        (∀ j < k, boundedOnRay (fun E => iteratedDeriv j Y (z E)) x ε) ∧
        boundedOnRay (fun E => MvPolynomial.eval (jetArguments (k-1) Y (z E)) R) x ε)

/-- The least relation has a nonzero separant as a germ. The common collar
supports the finite-order continuous trace, genuinely dense higher resonances,
and the differentiated identity above. Those support zero trace, reflection
and identity back to the initial germ. -/
def SeparantContract : Prop :=
  ∀ (p : Phase) (o : Observable) (J x₀ : ℝ), 0 < J → x₀ ∈ realInterval p →
    ∀ (r : ℕ) (P : MvPolynomial (Fin (r+2)) ℂ),
      let Y := susceptibilityGerm p J o
      let z₀ := initialCoordinate x₀ o
      let S := separantValue r P Y
      leastRelation z₀ Y r P →
        (¬ S =ᶠ[𝓝 z₀] (fun _ => 0)) ∧
        (∃ a b : ℝ, 0 < a ∧ a < b ∧ b < 2 ∧
          denseHighOrderEnergies p r a b ∧ prolongationOnCollar p o J a b r P ∧
          ∃ T : ℝ → ℂ, ContinuousOn T (Ioo a b) ∧
            (∀ x ∈ Ioo a b, Tendsto (fun E => S (collarCoordinate p o E))
              (𝓝[openUpper] (x : ℂ)) (𝓝 (T x))) ∧
            (∀ x ∈ Ioo a b, T x = 0)) ∧
        (S =ᶠ[𝓝 z₀] (fun _ => 0))

end
end LinIsing.ISO
