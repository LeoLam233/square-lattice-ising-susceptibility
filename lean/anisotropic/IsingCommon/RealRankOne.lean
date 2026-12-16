import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Ring

/-! Rank one by trace, and the mixed top exterior contraction identity. -/
namespace LinIsing.UISDC.RealSpin.CAR
noncomputable section
open Matrix
open scoped Matrix
variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

theorem rank_one_sandwich {P : Matrix Ω Ω ℂ} (hP : P * P = P) (ht : P.trace = 1)
    (Z : Matrix Ω Ω ℂ) : P * Z * P = (P * Z).trace • P := by
  let e := P.toLin'
  have he : IsIdempotentElem e := by
    change P.toLin'.comp P.toLin' = P.toLin'
    rw [← Matrix.toLin'_mul, hP]
  have hr : Module.finrank ℂ (LinearMap.range e) = 1 := by
    have t : (Module.finrank ℂ (LinearMap.range e) : ℂ) = 1 := by
      rw [← ((LinearMap.isProj_range_iff_isIdempotentElem _).mpr he).trace]
      exact (Matrix.trace_toLin'_eq P).trans ht
    exact_mod_cast t
  obtain ⟨v,_,hv⟩ := finrank_eq_one_iff'.mp hr
  obtain ⟨c,hc⟩ := hv ⟨e (Z.toLin' v),LinearMap.mem_range_self _ _⟩
  have hc' : c • (v : Ω → ℂ) = e (Z.toLin' v) := congrArg Subtype.val hc
  have h : P * Z * P = c • P := by
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_mul, map_smul]
    apply LinearMap.ext
    intro u
    change e (Z.toLin' (e u)) = c • e u
    obtain ⟨d,hd⟩ := hv ⟨e u,LinearMap.mem_range_self _ _⟩
    have hd' : d • (v : Ω → ℂ) = e u := congrArg Subtype.val hd
    rw [← hd', map_smul, map_smul, ← hc', smul_comm]
  have k := congrArg Matrix.trace h
  rw [Matrix.trace_mul_comm, ← mul_assoc, hP, Matrix.trace_smul, ht, smul_eq_mul, mul_one] at k
  rw [h, k]

theorem mixed_rank_one {P Q L M : Matrix Ω Ω ℂ}
    (hP : P * P = P) (htP : P.trace = 1)
    (hQ : Q * Q = Q) (htQ : Q.trace = 1)
    (hL : P * L = L) (hM : M * Q = M)
    (hs : Pᴴ = P) (hs' : Qᴴ = Q) :
    (L * M).trace * star ((L * M).trace) =
      (P * Q).trace * ((Lᴴ * L) * (M * Mᴴ)).trace := by
  let R := L * M
  have hp : P * R = R := by unfold R; rw [← mul_assoc, hL]
  have hq : R * Q = R := by unfold R; rw [mul_assoc, hM]
  have hq' : Q * Rᴴ = Rᴴ := by
    simpa only [Matrix.conjTranspose_mul, hs'] using congrArg Matrix.conjTranspose hq
  have f := rank_one_sandwich hP htP R
  rw [hp] at f
  have g := congrArg Matrix.conjTranspose f
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_smul, hs] at g
  have t : (R * P * Rᴴ).trace = R.trace * star R.trace := by
    rw [f, smul_mul_assoc, g, Matrix.trace_smul, Matrix.trace_smul, htP, smul_eq_mul,
      smul_eq_mul, mul_one]
  have h : R * P * Rᴴ = (P * Q).trace • (R * Rᴴ) := by
    calc
      R * P * Rᴴ = (R * Q) * P * (Q * Rᴴ) := by rw [hq,hq']
      _ = R * (Q * P * Q) * Rᴴ := by simp only [mul_assoc]
      _ = _ := by
        rw [rank_one_sandwich hQ htQ, Matrix.trace_mul_comm, mul_smul_comm, hq,
          smul_mul_assoc]
  rw [h, Matrix.trace_smul, smul_eq_mul] at t
  rw [← t]
  congr 1
  unfold R
  rw [Matrix.conjTranspose_mul, ← mul_assoc, Matrix.trace_mul_comm]
  simp only [mul_assoc]

end
end LinIsing.UISDC.RealSpin.CAR
