import IsingCommon.ISOContinuation
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! Extract the squared Vandermonde from the physical numerator of (3).
The quotient at coincident coordinates comes from the derivative of the angle
exponential; the normalization and restricted Jacobian are kept in the coefficient.
Source: isotropic-susceptibility.tex 353–379, 420–435. -/
namespace LinIsing.ISO

noncomputable section
open scoped BigOperators

def angleSecant (q₀ L s t : ℂ) : ℂ :=
  anglePoint (q₀ + L * t) * (L * Complex.I) * dslope Complex.exp 0 ((L * (s - t)) * Complex.I)

theorem chart_angle_difference (q₀ L s t : ℂ) :
    anglePoint (q₀ + L * s) - anglePoint (q₀ + L * t) = (s - t) * angleSecant q₀ L s t := by
  let h := (L * (s - t)) * Complex.I
  have hd : h * dslope Complex.exp 0 h = Complex.exp h - 1 := by
    simpa using sub_smul_dslope Complex.exp 0 h
  have ha : anglePoint (q₀ + L * s) = anglePoint (q₀ + L * t) * Complex.exp h := by
    unfold anglePoint h
    rw [← Complex.exp_add]
    congr 1
    ring
  rw [ha]
  calc
    _ = anglePoint (q₀ + L * t) * (Complex.exp h - 1) := by ring
    _ = anglePoint (q₀ + L * t) * (h * dslope Complex.exp 0 h) := by rw [hd]
    _ = _ := by unfold angleSecant h; ring

@[simp] theorem angleSecant_at_zero (q₀ L : ℂ) :
    angleSecant q₀ L 0 0 = anglePoint q₀ * (L * Complex.I) := by
  simp [angleSecant, Complex.deriv_exp]

def dividedPair (q₀ L s t u v : ℂ) : ℂ :=
  -(u * v) / (anglePoint (q₀ + L * s) * anglePoint (q₀ + L * t)) *
    (angleSecant q₀ L s t / (1 - u * v))^2

theorem chart_pair_factor (q₀ L s t u v : ℂ) :
    pairSquared u v (anglePoint (q₀ + L * s)) (anglePoint (q₀ + L * t)) =
      (s - t)^2 * dividedPair q₀ L s t u v := by
  rw [pairSquared, chart_angle_difference, dividedPair]
  ring

def vandermondeSquared {n : ℕ} (v : Fin n → ℂ) : ℂ :=
  pairProduct (fun i j => (v i - v j)^2)

def dividedPairs {n : ℕ} (q₀ L : ℂ) (v u : Fin n → ℂ) : ℂ :=
  pairProduct (fun i j => dividedPair q₀ L (v i) (v j) (u i) (u j))

theorem chart_product_factor {n : ℕ} (q₀ L : ℂ) (v u : Fin n → ℂ) :
    actualPairs u (fun i => q₀ + L * v i) = vandermondeSquared v * dividedPairs q₀ L v u := by
  unfold actualPairs vandermondeSquared dividedPairs
  rw [← pairProduct_mul]
  congr 1
  funext i j
  exact chart_pair_factor q₀ L (v i) (v j) (u i) (u j)

def chartNumerator {n : ℕ} (σ : Sign) (q₀ L : ℂ) (v u : Fin n → ℂ) : ℂ :=
  haarFactor n * L^(n-1) * (1 + signValue σ * ∏ i, u i) *
    dividedPairs q₀ L v u * ∏ i, oneBody (u i)

/-- Factor the same density that appears under the N−1 angular integrations in
the definition of particleCoefficient, not a putative leading-model density. -/
theorem constrained_density_factor {n : ℕ} (σ : Sign) (q₀ L : ℂ) (v u : Fin n → ℂ) :
    haarFactor n * L^(n-1) * bulkDensity σ u (fun i => q₀ + L * v i) =
      vandermondeSquared v * chartNumerator σ q₀ L v u / (1 - signValue σ * ∏ i, u i) := by
  unfold bulkDensity chartNumerator
  rw [chart_product_factor]
  ring

theorem dividedPair_at_center (q₀ L u : ℂ) :
    dividedPair q₀ L 0 0 u u = (L / 2 * oneBody u)^2 := by
  have hz : anglePoint q₀ ≠ 0 := Complex.exp_ne_zero _
  simp only [dividedPair, angleSecant_at_zero, mul_zero, add_zero, oneBody]
  rw [← pow_two]
  by_cases hu : 1 - u^2 = 0
  · simp [hu]
  · field_simp [hz, hu]
    ring_nf
    simp [Complex.I_sq]

/-- Independent coordinates on the constraint Σvᵢ=0. -/
def tangentCoordinates {m : ℕ} (v : Fin m → ℂ) : Fin (m+1) → ℂ :=
  Fin.snoc v (-∑ i, v i)

theorem tangent_sum_eq_zero {m : ℕ} (v : Fin m → ℂ) : ∑ i, tangentCoordinates v i = 0 := by
  rw [Fin.sum_univ_castSucc]
  simp [tangentCoordinates]

/-- The independent part of the affine graph v↦q₀+Lv. Its coordinate-wise
derivative matrix gives the Jacobian in the pulled-back complex volume form. -/
def graphDerivativeMatrix (m : ℕ) (q₀ L : ℂ) (v : Fin m → ℂ) : Matrix (Fin m) (Fin m) ℂ :=
  fun i j => deriv (fun z : ℂ => q₀ + L * (v i + if i = j then z else 0)) 0

theorem graphDerivativeMatrix_eq (m : ℕ) (q₀ L : ℂ) (v : Fin m → ℂ) :
    graphDerivativeMatrix m q₀ L v = Matrix.diagonal (fun _ => L) := by
  ext i j
  by_cases h : i = j
  · subst j
    simp [graphDerivativeMatrix]
  · simp [graphDerivativeMatrix, h, Matrix.diagonal_apply_ne]

theorem graph_jacobian (m : ℕ) (q₀ L : ℂ) (v : Fin m → ℂ) :
    (graphDerivativeMatrix m q₀ L v).det = L^m := by
  rw [graphDerivativeMatrix_eq, Matrix.det_diagonal]
  simp

def centerWeight (n : ℕ) (ψ : ℝ) : ℝ :=
  ((n.factorial : ℝ) * (2 * Real.pi)^(n-1))⁻¹ * 2 *
    (((2 : ℝ)⁻¹ * (Real.sin ψ)⁻¹)^2)^pairCount n * ((Real.sin ψ)⁻¹)^n

def commonCenterPhase (n : ℕ) (L : ℂ) : ℂ :=
  L^(n-1) * (((L * Complex.I⁻¹)^2)^pairCount n) * (Complex.I⁻¹)^n

theorem centerWeight_pos {n : ℕ} {ψ : ℝ} (h₀ : 0 < ψ) (hπ : ψ < Real.pi) :
    0 < centerWeight n ψ := by
  have hs := Real.sin_pos_of_pos_of_lt_pi h₀ hπ
  unfold centerWeight
  positivity

theorem commonCenterPhase_formula {n : ℕ} (hn : 1 ≤ n) (L : ℂ) :
    commonCenterPhase n L = (Complex.I^(n*n))⁻¹ * L^(n*n-1) := by
  have hd := twice_pairCount_add n
  have hL : n - 1 + 2 * pairCount n = n*n - 1 := by omega
  unfold commonCenterPhase
  rw [← pow_mul, mul_pow]
  calc
    _ = L^(n-1 + 2 * pairCount n) * (Complex.I⁻¹)^(2 * pairCount n + n) := by
      simp only [pow_add]
      ring
    _ = _ := by rw [hL, hd, inv_pow]; ring

theorem commonCenterPhase_ne_zero {n : ℕ} {L : ℂ} (hL : L ≠ 0) : commonCenterPhase n L ≠ 0 := by
  unfold commonCenterPhase
  have hi := inv_ne_zero Complex.I_ne_zero
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hL)
    (pow_ne_zero _ (pow_ne_zero _ (mul_ne_zero hL hi)))) (pow_ne_zero _ hi)

theorem chartNumerator_at_center {σ : Sign} {n : ℕ} {ψ : ℝ}
    (h₀ : 0 < ψ) (hπ : ψ < Real.pi) (hg : onGrid σ n ψ) (q₀ L : ℂ) :
    chartNumerator (n := n) σ q₀ L (fun _ => 0) (fun _ => upperRoot (Real.cos ψ : ℂ)) =
      (centerWeight n ψ : ℂ) * commonCenterPhase n L := by
  let u := upperRoot (Real.cos ψ : ℂ)
  have hprod : signValue σ * u^n = 1 := by
    rw [resonant_upperRoot_power h₀ hπ hg, ← pow_two, signValue_sq]
  have hbody := oneBody_at_interior_angle h₀ hπ
  unfold chartNumerator dividedPairs
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    dividedPair_at_center, pairProduct_const]
  change haarFactor n * L^(n-1) * (1 + signValue σ * u^n) *
    ((L / 2 * oneBody u)^2)^pairCount n * (oneBody u)^n = _
  rw [hprod]
  dsimp only [u]
  rw [hbody]
  unfold haarFactor centerWeight commonCenterPhase
  simp only [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_natCast,
    Complex.ofReal_ofNat, mul_inv_rev, div_eq_mul_inv, mul_pow]
  ring

/-- In an actual regular collision, cos ψ = x−cos q₀, with ψ on both the
physical upper sheet and the signed grid, so the preceding calculation applies
to every collision, including off-diagonal ones. -/
theorem every_collision_center {σ : Sign} {x q : ℝ} {n : ℕ} (h₀ : 0 < x) (h₂ : x < 2)
    (hc : isCollision σ x n q) (L : ℂ) :
    0 < centerWeight n (boundaryPhase x q) ∧
    chartNumerator (n := n) σ (q : ℂ) L (fun _ => 0)
        (fun _ => upperRoot ((x : ℂ) - Complex.cos (q : ℂ))) =
      (centerWeight n (boundaryPhase x q) : ℂ) * commonCenterPhase n L := by
  obtain ⟨hψ₀, hψπ, hcos⟩ := interior_phase h₀ h₂ hc.1
  refine ⟨centerWeight_pos hψ₀ hψπ, ?_⟩
  have hcplx : ((Real.cos (boundaryPhase x q) : ℝ) : ℂ) = (x : ℂ) - Complex.cos (q : ℂ) := by
    rw [hcos, Complex.ofReal_sub, Complex.ofReal_cos]
  rw [← hcplx]
  exact chartNumerator_at_center hψ₀ hψπ hc.2.2 q L

end
end LinIsing.ISO
