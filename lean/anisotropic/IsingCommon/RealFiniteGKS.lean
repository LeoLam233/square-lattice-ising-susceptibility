import IsingCommon.RealGHSRows

/-!
# GKS positivity and comparison by finite nonnegative tilts

The two-copy sign change gives nonnegative monomials in X=σ+τ, Y=σ−τ.
The class Positive includes products of spins at arbitrary vertices and
positive linear combinations of such products. Its exponential closure
gives finite comparison directly, without coupling interpolation.
-/
namespace LinIsing.UISDC.RealSpin.Two
noncomputable section
open Replica BoundaryJets.Physical Graph IsingBulk.Anisotropic.PhysicalField
open scoped BigOperators
open Filter

abbrev Row := Bool × Bool
def X (r : Row) := Four.b r.1 + Four.b r.2
def Y (r : Row) := Four.b r.1 - Four.b r.2

def Local (u : Row → ℝ) := ∃ a b : ℕ, u = fun r => X r ^ a * Y r ^ b

theorem local_one : Local (fun _ => 1) := by
  refine ⟨0, 0, ?_⟩
  funext r
  simp

theorem neg_pair (z : ℝ) (k : ℕ) : 0 ≤ (-z) ^ k + z ^ k := by
  rcases Nat.even_or_odd k with h | h
  · rw [h.neg_pow]
    exact add_nonneg (h.pow_nonneg _) (h.pow_nonneg _)
  · rw [h.neg_pow]
    simp

theorem local_pos (u : Row → ℝ) (hu : Local u) : 0 ≤ ∑ r, u r := by
  obtain ⟨a, b, rfl⟩ := hu
  rw [Fintype.sum_prod_type]
  cases a <;> cases b <;> simp [X, Y, Four.b] <;> norm_num <;> rw [add_comm] <;> exact neg_pair _ _
  
variable {V : Type} [Fintype V] [DecidableEq V]

theorem localX (v : V) : Acts Local (fun s => X (s v)) := by
  apply Acts.at_site v X
  rintro _ ⟨a,b,rfl⟩
  refine ⟨a+1,b,?_⟩
  funext r
  rw [pow_succ]
  ring

theorem localY (v : V) : Acts Local (fun s => Y (s v)) := by
  apply Acts.at_site v Y
  rintro _ ⟨a,b,rfl⟩
  refine ⟨a,b+1,?_⟩
  funext r
  rw [pow_succ]
  ring

def pack (V : Type) : (V → Bool) × (V → Bool) ≃ (V → Row) where
  toFun s v := (s.1 v, s.2 v)
  invFun r := (fun v => (r v).1, fun v => (r v).2)
  left_inv _ := rfl
  right_inv _ := rfl

abbrev Obs (V : Type) := (V → Bool) → ℝ
def P (A : Obs V) (s : V → Row) := A (fun v => (s v).1) + A (fun v => (s v).2)
def M (A : Obs V) (s : V → Row) := A (fun v => (s v).1) - A (fun v => (s v).2)

def Positive (A : Obs V) := Acts Local (P A) ∧ Acts Local (M A)

variable {A B H : Obs V}

theorem Positive.spin (x : V) : Positive (fun σ => sgn σ x) := ⟨localX x, localY x⟩

theorem Positive.const {c : ℝ} (hc : 0 ≤ c) : Positive (fun _ : V → Bool => c) :=
  ⟨Acts.const (add_nonneg hc hc), Acts.const (sub_nonneg.mpr le_rfl)⟩

theorem Positive.add (ha : Positive A) (hb : Positive B) :
    Positive (fun σ => A σ + B σ) := by
  constructor
  · have e : P (fun σ => A σ + B σ) = fun s => P A s + P B s := by funext s; unfold P; ring
    rw [e]
    exact ha.1.add hb.1
  · have e : M (fun σ => A σ + B σ) = fun s => M A s + M B s := by funext s; unfold M; ring
    rw [e]
    exact ha.2.add hb.2

theorem Positive.mul (ha : Positive A) (hb : Positive B) :
    Positive (fun σ => A σ * B σ) := by
  constructor
  · have e : P (fun σ => A σ * B σ) =
        fun s => (1/2 : ℝ) * (P A s * P B s + M A s * M B s) := by
      funext s; unfold P M; ring
    rw [e]
    exact (Acts.const (by norm_num : (0:ℝ)≤1/2)).mul ((ha.1.mul hb.1).add (ha.2.mul hb.2))
  · have e : M (fun σ => A σ * B σ) =
        fun s => (1/2 : ℝ) * (P A s * M B s + M A s * P B s) := by
      funext s; unfold P M; ring
    rw [e]
    exact (Acts.const (by norm_num : (0:ℝ)≤1/2)).mul ((ha.1.mul hb.2).add (ha.2.mul hb.1))

theorem Positive.pow (ha : Positive A) (k : ℕ) : Positive (fun σ => A σ ^ k) := by
  induction k with
  | zero => simpa only [pow_zero] using (Positive.const (V:=V) zero_le_one)
  | succ _ ih => simpa only [pow_succ] using ih.mul ha

theorem Positive.sum {ι : Type} (I : Finset ι) (f : ι → Obs V)
    (hf : ∀ i ∈ I, Positive (f i)) : Positive (fun σ => ∑ i ∈ I, f i σ) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using (Positive.const (V:=V) (le_refl (0:ℝ)))
  | @insert j I hj ih =>
    simpa only [Finset.sum_insert hj] using (hf j (Finset.mem_insert_self j I)).add
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

theorem Positive.prod {ι : Type} (I : Finset ι) (f : ι → Obs V)
    (hf : ∀ i ∈ I, Positive (f i)) : Positive (fun σ => ∏ i ∈ I, f i σ) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using (Positive.const (V:=V) zero_le_one)
  | @insert j I hj ih =>
    simpa only [Finset.prod_insert hj] using (hf j (Finset.mem_insert_self j I)).mul
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

theorem Positive.exp (ha : Positive A) : Positive (fun σ => Real.exp (A σ)) := by
  let f := fun n σ => ∑ k ∈ Finset.range n, A σ ^ k / (k.factorial : ℝ)
  have hf (n) : Positive (f n) := by
    apply Positive.sum (Finset.range n) (fun k σ => A σ ^ k / (k.factorial : ℝ))
    intro k _
    simp only [div_eq_mul_inv]
    exact (ha.pow k).mul (Positive.const (by positivity))
  have ht (σ) : Tendsto (fun n => f n σ) atTop (nhds (Real.exp (A σ))) := by
    rw [Real.exp_eq_exp_ℝ]
    exact (NormedSpace.expSeries_div_hasSum_exp (A σ)).tendsto_sum_nat
  exact ⟨Acts.of_limit (fun n => (hf n).1) (fun s => (ht _).add (ht _)),
    Acts.of_limit (fun n => (hf n).2) (fun s => (ht _).sub (ht _))⟩

theorem covariance_nonneg (hh : Positive H) (ha : Positive A) (hb : Positive B) :
    0 ≤ covariance (Graph.weights H) A B := by
  have hsum := ((hh.1.exp).mul (ha.2.mul hb.2)).sum_nonneg local_one local_pos
  let norm := ∑ σ, Real.exp (H σ)
  have hw (s) : square (Graph.weights H) s =
      Real.exp (P H (pack V s)) / norm ^ 2 := by
    change Real.exp (H s.1) / norm * (Real.exp (H s.2) / norm) =
      Real.exp (H s.1 + H s.2) / norm ^ 2
    rw [Real.exp_add, div_mul_div_comm, sq]
  have hp : 0 ≤ mean (square (Graph.weights H)) (fun s => minus A s * minus B s) := by
    change 0 ≤ ∑ s, square (Graph.weights H) s * (M A (pack V s) * M B (pack V s))
    simp_rw [hw]
    simp only [div_mul_eq_mul_div, ← Finset.sum_div]
    rw [(pack V).sum_comp (fun r => Real.exp (P H r) * (M A r * M B r))]
    exact div_nonneg hsum (sq_nonneg _)
  rw [avg_minus_minus (norm_weight _)] at hp
  linarith only [hp]

/-- GKS II on any finite graph and for arbitrary observed pair products. -/
theorem pair_gks {E U : Type} [Fintype E] [Fintype U] (a b : E → V) (J : E → ℝ)
    (i : U → V) (h : U → ℝ) (hJ : ∀ e, 0 ≤ J e) (hh : ∀ u, 0 ≤ h u)
    (x y z t : V) :
    0 ≤ covariance (Graph.weights (exponent a b J i h))
      (fun σ => sgn σ x * sgn σ y) (fun σ => sgn σ z * sgn σ t) := by
  apply covariance_nonneg _ ((Positive.spin x).mul (Positive.spin y))
    ((Positive.spin z).mul (Positive.spin t))
  exact (Positive.sum Finset.univ (fun e σ => J e * sgn σ (a e) * sgn σ (b e))
      (fun e _ => ((Positive.const (hJ e)).mul (Positive.spin (a e))).mul (Positive.spin (b e)))).add
    (Positive.sum Finset.univ (fun u σ => h u * sgn σ (i u))
      (fun u _ => (Positive.const (hh u)).mul (Positive.spin (i u))))

end
end LinIsing.UISDC.RealSpin.Two
