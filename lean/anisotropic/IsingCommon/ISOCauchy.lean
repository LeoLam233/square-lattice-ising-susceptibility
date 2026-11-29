import IsingCommon.ISOAlgebra
import IsingCommon.ManuscriptCauchyKernel

/-! The Cauchy determinant on the true complete unordered pair product,
including repeated points (the determinant and product then both vanish).
The cleared two-family Cauchy determinant gives two alternating Vandermonde
factors by degree, and the original v_N w_N=1 residue fixes their scalar.
The common specialization is applied twice to the true density in the
proof of the common-contour lemma, lines 152–163. -/
namespace LinIsing.ISO

noncomputable section
open scoped BigOperators

def cauchyRow {N : ℕ} (v : Fin N → ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  fun i j => 1 + pairH (v i) (v j)

theorem cauchy_det {n : ℕ} (v : Fin n → ℂ) (hgap : ∀ i j, 1-v i*v j ≠ 0) :
    (cauchyRow v).det = pairProduct (fun i j => (pairH (v i) (v j))^2) :=
  LinIsing.ManuscriptCauchy.kernel_cauchy v hgap

/-- This applies pointwise to real or translated complex angles on any common
energy fiber. The off-pole condition for the angular determinant appears only
in this identity; the actual left-hand density has its removable value there. -/
theorem physical_determinant_identity {N : ℕ} (E : ℂ) (q u : Fin N → ℂ)
    (hdisp : ∀ i, solvesDispersion (E - Complex.cos (q i)) (u i))
    (hU : ∀ i j, 1-u i*u j ≠ 0)
    (hZ : ∀ i j, 1-anglePoint (q i)*anglePoint (q j) ≠ 0) :
    actualPairs u q ^ 2 = (cauchyRow (fun i => anglePoint (q i))).det * (cauchyRow u).det := by
  let z := fun i => anglePoint (q i)
  have hpair (i j : Fin N) : pairSquared (u i) (u j) (z i) (z j) =
      pairH (z i) (z j) * pairH (u i) (u j) := by
    apply canceled_pair_eq_H (dispersion_ne_zero (hdisp i)) (dispersion_ne_zero (hdisp j))
      (Complex.exp_ne_zero _) (Complex.exp_ne_zero _) (hU i j) (hZ i j)
    rw [dispersion_sum (hdisp i), dispersion_sum (hdisp j)]
    change 2 * (E - Complex.cos (q i)) + (anglePoint (q i) + (anglePoint (q i))⁻¹) =
      2 * (E - Complex.cos (q j)) + (anglePoint (q j) + (anglePoint (q j))⁻¹)
    rw [anglePoint_trace, anglePoint_trace]
    ring
  change (pairProduct (fun i j => pairSquared (u i) (u j) (z i) (z j))) ^ 2 =
    (cauchyRow z).det * (cauchyRow u).det
  simp_rw [hpair]
  rw [pairProduct_mul, mul_pow, cauchy_det z hZ, cauchy_det u hU]
  simp [pairProduct, Finset.prod_pow]

end
end LinIsing.ISO
