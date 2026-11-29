import IsingCommon.ISOCollision
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! A positive angular factor on the *constrained Euclidean unit sphere*,
with the measure induced by any nonzero additive Haar measure on the hyperplane.
Lines 376–384 and 454–459. -/
namespace LinIsing.ISO

noncomputable section
open Filter MeasureTheory Set
open scoped BigOperators Topology

abbrev AnglesEuclidean (n : ℕ) := EuclideanSpace ℝ (Fin n)

def tangentPlane (n : ℕ) : Submodule ℝ (AnglesEuclidean n) where
  carrier := {v | ∑ i, v i = 0}
  zero_mem' := by simp
  add_mem' {a b} ha hb := by
    change ∑ i, (a i + b i) = 0
    rw [Finset.sum_add_distrib, ha, hb, add_zero]
  smul_mem' c a ha := by
    change ∑ i, c * a i = 0
    rw [← Finset.mul_sum, ha, mul_zero]

def coordinatePoint (n : ℕ) : AnglesEuclidean n := WithLp.toLp 2
  (fun i : Fin n => (i.val : ℝ) - (∑ j : Fin n, (j.val : ℝ)) / n)

theorem coordinatePoint_in_plane {n : ℕ} (hn : 2 ≤ n) : coordinatePoint n ∈ tangentPlane n := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  change (∑ i : Fin n, ((i.val : ℝ) - (∑ j : Fin n, (j.val : ℝ)) / n)) = 0
  rw [Finset.sum_sub_distrib]
  simp
  field_simp
  ring

theorem coordinatePoint_injective (n : ℕ) : Function.Injective (fun i : Fin n => coordinatePoint n i) := by
  intro i j h
  have he : (i.val : ℝ) = (j.val : ℝ) := sub_left_inj.mp h
  exact Fin.ext (by exact_mod_cast he)

theorem distinct_direction_exists {n : ℕ} (hn : 2 ≤ n) :
    ∃ ω : Metric.sphere (0 : tangentPlane n) 1,
      Function.Injective (fun i : Fin n => ((ω.val : tangentPlane n) : AnglesEuclidean n) i) := by
  let v : tangentPlane n := ⟨coordinatePoint n, coordinatePoint_in_plane hn⟩
  have hcoord : Function.Injective (fun i : Fin n => (v : AnglesEuclidean n) i) := coordinatePoint_injective n
  have hv : v ≠ 0 := by
    intro hv
    let i : Fin n := ⟨0, by omega⟩
    let j : Fin n := ⟨1, by omega⟩
    have hc : (v : AnglesEuclidean n) i = (v : AnglesEuclidean n) j := by rw [hv]; rfl
    have hin := congrArg Fin.val (hcoord hc)
    exact Nat.zero_ne_one hin
  have hnorm := norm_pos_iff.mpr hv
  let w := (‖v‖)⁻¹ • v
  have hw : w ∈ Metric.sphere (0 : tangentPlane n) 1 := by
    rw [Metric.mem_sphere, dist_zero_right]
    unfold w
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hnorm.le), inv_mul_cancel₀ hnorm.ne']
  refine ⟨⟨w, hw⟩, ?_⟩
  intro i j hc
  change ‖v‖⁻¹ * (v : AnglesEuclidean n) i = ‖v‖⁻¹ * (v : AnglesEuclidean n) j at hc
  exact hcoord (mul_left_cancel₀ (inv_ne_zero hnorm.ne') hc)

def angularVandermonde (n : ℕ) (ω : Metric.sphere (0 : tangentPlane n) 1) : ℝ :=
  ∏ j : Fin n, ∏ i : Fin j.val,
    (((ω.val : tangentPlane n) : AnglesEuclidean n) ⟨i.val, i.isLt.trans j.isLt⟩ -
      ((ω.val : tangentPlane n) : AnglesEuclidean n) j)^2

theorem continuous_angularVandermonde (n : ℕ) : Continuous (angularVandermonde n) := by
  have hc (i : Fin n) : Continuous (fun ω : Metric.sphere (0 : tangentPlane n) 1 =>
      ((ω.val : tangentPlane n) : AnglesEuclidean n) i) :=
    (PiLp.continuous_apply (p := 2) (β := fun _ : Fin n => ℝ) i).comp (continuous_subtype_val.comp continuous_subtype_val)
  unfold angularVandermonde
  apply continuous_finsetProd
  intro j _
  apply continuous_finsetProd
  intro i _
  exact ((hc ⟨i.val, i.isLt.trans j.isLt⟩).sub (hc j)).pow 2

theorem angularVandermonde_nonneg (n : ℕ) (ω : Metric.sphere (0 : tangentPlane n) 1) :
    0 ≤ angularVandermonde n ω :=
  Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => sq_nonneg _

theorem angularVandermonde_nonzero_of_distinct {n : ℕ} {ω : Metric.sphere (0 : tangentPlane n) 1}
    (h : Function.Injective (fun i : Fin n => ((ω.val : tangentPlane n) : AnglesEuclidean n) i)) :
    angularVandermonde n ω ≠ 0 := by
  unfold angularVandermonde
  apply Finset.prod_ne_zero_iff.mpr
  intro j _
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  apply pow_ne_zero
  apply sub_ne_zero.mpr
  apply h.ne
  exact fun he => (Nat.ne_of_lt i.isLt) (congrArg Fin.val he)

/-- Nonzero Haar normalization on the constrained plane gives positive angular
Vandermonde mass. The normalized surface measure arises from radial decomposition. -/
theorem angular_mass_pos {n : ℕ} (hn : 2 ≤ n) [MeasurableSpace (tangentPlane n)]
    [BorelSpace (tangentPlane n)] (μ : Measure (tangentPlane n)) [μ.IsAddHaarMeasure] :
    0 < ∫ ω, angularVandermonde n ω ∂μ.toSphere := by
  obtain ⟨ω, hw⟩ := distinct_direction_exists hn
  have hf := continuous_angularVandermonde n
  apply integral_pos_of_integrable_nonneg_nonzero hf
    (hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (angularVandermonde_nonneg n)
  exact angularVandermonde_nonzero_of_distinct hw

end
end LinIsing.ISO
