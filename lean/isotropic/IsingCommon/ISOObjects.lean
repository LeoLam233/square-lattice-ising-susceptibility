import IsingCommon.ISOTransfer
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! The coefficients are defined by the physical disk root and the canceled
pair in equation (1). The site integral uses the product Lebesgue measure on
the angle cube. The constrained integral fixes the last angle and uses N−1
independent Lebesgue coordinates with positive Haar normalization (3). -/
namespace LinIsing.ISO

noncomputable section
open scoped BigOperators Topology
open MeasureTheory Filter Set

def pairProduct {n : ℕ} (f : Fin n → Fin n → ℂ) : ℂ :=
  ∏ j : Fin n, ∏ i : Fin j.val, f ⟨i.val, i.isLt.trans j.isLt⟩ j

theorem pairProduct_mul {n : ℕ} (f g : Fin n → Fin n → ℂ) :
    pairProduct (fun i j => f i j * g i j) = pairProduct f * pairProduct g := by
  simp [pairProduct, Finset.prod_mul_distrib]

theorem sum_finite_ranks (n : ℕ) : (∑ i : Fin n, i.val) = pairCount n := by
  induction n with
  | zero => simp [pairCount]
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simpa [pairCount] using congrArg (fun a => a + n) ih

theorem pairProduct_const (n : ℕ) (a : ℂ) :
    pairProduct (n := n) (fun _ _ => a) = a ^ pairCount n := by
  simp [pairProduct, Finset.prod_pow_eq_pow_sum, sum_finite_ranks]

def anglePoint (q : ℂ) : ℂ := Complex.exp (q * Complex.I)

def pairSquared (u v z w : ℂ) : ℂ := -(u * v) / (z * w) * ((z - w) / (1 - u * v)) ^ 2

def oneBody (u : ℂ) : ℂ := 2 * u / (1 - u ^ 2)

def angleRoot (E q : ℂ) : ℂ := diskRoot (E - Complex.cos q)

def actualPairs {n : ℕ} (u q : Fin n → ℂ) : ℂ :=
  pairProduct (fun i j => pairSquared (u i) (u j) (anglePoint (q i)) (anglePoint (q j)))

def bulkDensity {n : ℕ} (σ : Sign) (u q : Fin n → ℂ) : ℂ :=
  ((1 + signValue σ * ∏ i, u i) / (1 - signValue σ * ∏ i, u i)) *
    actualPairs u q * ∏ i, oneBody (u i)

def angularCube (n : ℕ) : Set (Fin n → ℝ) :=
  pi univ (fun _ => Icc (-Real.pi) Real.pi)

def siteCoefficient (N A : ℕ) (B : ℤ) (E : ℂ) : ℂ :=
  ((N.factorial : ℂ) * (2 * (Real.pi : ℂ)) ^ N)⁻¹ *
    ∫ q in angularCube N,
      actualPairs (fun i => angleRoot E (q i)) (fun i => (q i : ℂ)) *
      ∏ i, (angleRoot E (q i)) ^ A * (anglePoint (q i)) ^ B * oneBody (angleRoot E (q i))

def signAngle : Sign → ℝ
  | .plus => 0
  | .minus => Real.pi

def constrainedAngles {m : ℕ} (σ : Sign) (q : Fin m → ℝ) : Fin (m+1) → ℝ :=
  Fin.snoc q (signAngle σ - ∑ i, q i)

def haarFactor (N : ℕ) : ℂ :=
  ((N.factorial : ℂ) * (2 * (Real.pi : ℂ)) ^ (N - 1))⁻¹

def particleCoefficient (σ : Sign) : ℕ → ℂ → ℂ
  | 0, _ => 0
  | m + 1, E =>
    haarFactor (m + 1) * ∫ a in angularCube m,
      bulkDensity σ (fun i => angleRoot E (constrainedAngles σ a i))
        (fun i => (constrainedAngles σ a i : ℂ))

def particleNumber : Phase → ℕ → ℕ
  | .high, k => 2 * k + 1
  | .low, k => 2 * (k + 1)

def fullEnergy (p : Phase) (σ : Sign) (E : ℂ) : ℂ :=
  ∑' m : ℕ, particleCoefficient σ (particleNumber p m) E

def tailEnergy (p : Phase) (σ : Sign) (cutoff : ℕ) (E : ℂ) : ℂ :=
  ∑' m : ℕ, if cutoff < particleNumber p m then particleCoefficient σ (particleNumber p m) E else 0

def energy (s : ℂ) : ℂ := s + s⁻¹

def prefactor : Phase → ℂ → ℂ
  | .high, s => (1 - s^4) ^ (4⁻¹ : ℂ) / s
  | .low, s => (1 - s⁻¹^4) ^ (4⁻¹ : ℂ)

def reduced (p : Phase) (s : ℂ) : ℂ :=
  if p = .high ∧ s = 0 then 1 else prefactor p s * fullEnergy p .plus (energy s)

def complexDomain : Phase → Set ℂ
  | .high => {s | ‖s‖ < 1}
  | .low => {s | 1 < ‖s‖}

def realInterval : Phase → Set ℝ
  | .high => Ioo 0 1
  | .low => Ioi 1

def ray (x ε t : ℝ) : ℂ := (x : ℂ) + (1 + (ε : ℂ) * Complex.I)^2 * (t : ℂ)

def boundedOnRay (f : ℂ → ℂ) (x ε : ℝ) : Prop :=
  ∃ C : ℝ, ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖f (ray x ε t)‖ ≤ C

/-- Named target, not a theorem. No particular factors, phase, local periods,
finite remainder bounds or tail traces occur as hypotheses in this type. -/
def FirstResonanceContract : Prop :=
  ∀ p σ x, admittedGridEnergy p σ x → ∀ n, leastResonantOrder p σ x n →
    ∃ ε : ℝ, 0 < ε ∧
      Tendsto (fun t : ℝ => ‖iteratedDeriv (criticalOrder n) (fullEnergy p σ) (ray x ε t)‖)
        (𝓝[>] 0) atTop ∧
      ∀ j < criticalOrder n, boundedOnRay (iteratedDeriv j (fullEnergy p σ)) x ε

end
end LinIsing.ISO
