import IsingCommon.RealGHSRows
import IsingCommon.UISDCEqualProofExternalGraph

/-!
# Griffiths–Hurst–Sherman inequality, with no external graph hypotheses

Tensor the four-replica calculation over the actual vertices. Vertex
labels and edge labels are arbitrary, so the argument allows loops,
repeated bonds, repeated fields, and coincident observed vertices. The
simple-graph version follows via the manuscript's equivalence.
-/
namespace LinIsing.UISDC.RealSpin.Four
noncomputable section
open Replica BoundaryJets.Physical Graph IsingBulk.Anisotropic.PhysicalField
open scoped BigOperators

variable {V E H : Type} [Fintype V] [DecidableEq V] [Fintype E] [Fintype H]

abbrev Quad (Ω : Type) := (Ω × Ω) × (Ω × Ω)

def pack (V : Type) : Quad (V → Bool) ≃ (V → Row) where
  toFun s v := ((s.1.1 v, s.1.2 v), (s.2.1 v, s.2.2 v))
  invFun r := ((fun v => (r v).1.1, fun v => (r v).1.2),
               (fun v => (r v).2.1, fun v => (r v).2.2))
  left_inv _ := rfl
  right_inv _ := rfl

def bond (r t : Row) :=
  (1/4 : ℝ) * (X r * X t + Y r * Y t + Z r * Z t + W r * W t)

theorem bond_expansion (r t : Row) : bond r t =
    b r.1.1 * b t.1.1 + b r.1.2 * b t.1.2 + (b r.2.1 * b t.2.1 + b r.2.2 * b t.2.2) := by
  unfold bond X Y Z W
  ring

theorem bond_acts (i j : V) : Acts Local (fun s => bond (s i) (s j)) :=
  (Acts.const (by norm_num : (0:ℝ) ≤ 1/4)).mul
    (((((localX i).mul (localX j)).add ((localY i).mul (localY j))).add
      ((localZ i).mul (localZ j))).add ((localW i).mul (localW j)))

def total (a d : E → V) (J : E → ℝ) (i : H → V) (h : H → ℝ) (s : V → Row) :=
  (∑ e, J e * bond (s (a e)) (s (d e))) + ∑ u, h u * X (s (i u))

theorem total_acts (a d : E → V) (J : E → ℝ) (i : H → V) (h : H → ℝ)
    (hJ : ∀ e, 0 ≤ J e) (hh : ∀ u, 0 ≤ h u) :
    Acts Local (total a d J i h) :=
  (Acts.finset_sum Finset.univ _ (fun e => (Acts.const (hJ e)).mul (bond_acts (a e) (d e)))).add
    (Acts.finset_sum Finset.univ _ (fun u => (Acts.const (hh u)).mul (localX (i u))))

omit [Fintype V] [DecidableEq V] in
theorem total_pack (a d : E → V) (J : E → ℝ) (i : H → V) (h : H → ℝ)
    (s : Quad (V → Bool)) :
    total a d J i h (pack V s) =
      exponent a d J i h s.1.1 + exponent a d J i h s.1.2 +
        (exponent a d J i h s.2.1 + exponent a d J i h s.2.2) := by
  simp only [total, bond_expansion, X, pack, Equiv.coe_fn_mk, exponent, b, sgn,
    mul_add, Finset.sum_add_distrib, mul_assoc]
  ring!

theorem weight_pack (a d : E → V) (J : E → ℝ) (i : H → V) (h : H → ℝ)
    (s : Quad (V → Bool)) :
    square (square (Graph.weights (exponent a d J i h))) s =
      Real.exp (total a d J i h (pack V s)) / (∑ σ, Real.exp (exponent a d J i h σ)) ^ 4 := by
  rw [total_pack]
  simp only [square, Graph.weights, Real.exp_add, div_mul_div_comm]
  ring

/-- Finite labelled graph GHS, including arbitrary vertex-dependent fields. -/
theorem finite_graph_ghs : Graph.publishedFiniteGraphGHS := by
  intro V E H _ _ _ _ a d J i h hJ hh x y z
  let A := fun σ : V → Bool => sgn σ x
  let B := fun σ : V → Bool => sgn σ y
  let C := fun σ : V → Bool => sgn σ z
  let p := Graph.weights (exponent a d J i h)
  let F := fun r : V → Row => Y (r x) * Z (r y) * W (r z)
  have g : Acts Local F := ((localY x).mul (localZ y)).mul (localW z)
  have hsum := (((total_acts a d J i h hJ hh).exp).mul g).sum_nonneg local_one local_pos
  let norm := ∑ σ, Real.exp (exponent a d J i h σ)
  have hnorm : 0 ≤ norm ^ 4 := by positivity
  have hpos : 0 ≤ mean (square (square p))
      (fun s => minus (plus A) s * plus (minus B) s * (-minus (minus C) s)) := by
    change 0 ≤ ∑ s : Quad (V → Bool), square (square (Graph.weights (exponent a d J i h))) s *
      F (pack V s)
    simp_rw [weight_pack]
    have he := (pack V).sum_comp (fun r => Real.exp (total a d J i h r) * F r)
    simp only [div_mul_eq_mul_div, ← Finset.sum_div]
    rw [he]
    exact div_nonneg hsum hnorm
  rw [four_to_cumulant (norm_weight _)] at hpos
  change thirdCumulant p A B C ≤ 0
  linarith only [hpos]

/-- Literal simple-graph input of both paper projects. -/
theorem simple_graph_ghs : Graph.publishedSimpleGraphGHS :=
  Graph.simpleGraph_iff_labelled.mpr finite_graph_ghs

theorem box_ghs : FiniteIsingGHS := Graph.squareBox_GHS finite_graph_ghs

end
end LinIsing.UISDC.RealSpin.Four
