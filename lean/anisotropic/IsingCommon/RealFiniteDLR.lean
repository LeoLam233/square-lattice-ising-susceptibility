import IsingCommon.UISDCManuscriptFieldResponse
import IsingCommon.UISDCFullDLR

/-! Resampling identities in finite boxes and preservation of finite support.
The kernels here are exactly those in External.homogeneousGibbs. -/
namespace LinIsing.UISDC.RealSpin.Plus
noncomputable section
open Gibbs EnergyField External BoundaryJets.Physical Filter Set MeasureTheory
open scoped BigOperators Topology

abbrev FunctionOnSpins := Configuration → ℝ

def ker (x y : ℝ) (V : Finset LatticeSite) (f : FunctionOnSpins) : FunctionOnSpins :=
  fun ξ => ∑ a : V → Bool, f (splice V ξ a) * conditionalWeight x y V ξ a

def extMean (x y : ℝ) (W : Finset LatticeSite) (f : FunctionOnSpins) :=
  boundaryMean x y W (fun _ => true) (fun a => f (splice W (fun _ => true) a))

theorem splice_twice (V : Finset LatticeSite) (ξ : Configuration) (a b : V → Bool) :
    splice V (splice V ξ a) b = splice V ξ b := by
  funext i
  by_cases hi : i ∈ V <;> simp [splice, hi]

theorem conditional_twice (x y : ℝ) (V : Finset LatticeSite) (ξ : Configuration) (a b : V → Bool) :
    conditionalWeight x y V (splice V ξ a) b = conditionalWeight x y V ξ b := by
  simp only [conditionalWeight, splice_twice]

theorem ker_splice (x y : ℝ) (V : Finset LatticeSite) (f : FunctionOnSpins)
    (ξ : Configuration) (a : V → Bool) :
    ker x y V f (splice V ξ a) = ker x y V f ξ := by
  simp only [ker, conditional_twice, splice_twice]

theorem ker_eq (x y : ℝ) (V : Finset LatticeSite) (f : FunctionOnSpins) (ξ : Configuration) :
    ker x y V f ξ * (∑ a, Real.exp (physicalLogWeight x y V ξ a)) =
      ∑ a, f (splice V ξ a) * Real.exp (physicalLogWeight x y V ξ a) := by
  have hp : (∑ a, Real.exp (physicalLogWeight x y V ξ a)) ≠ 0 := by positivity
  change (∑ a, f (splice V ξ a) * boltzmann (physicalLogWeight x y V ξ) a) * _ = _
  simp only [boltzmann, ← mul_div_assoc, ← Finset.sum_div, div_mul_cancel₀ _ hp]

theorem extMean_ker (x y : ℝ) {V W : Finset LatticeSite} (h : V ⊆ W)
    (f : FunctionOnSpins) : extMean x y W (ker x y V f) = extMean x y W f := by
  let ξ : Configuration := fun _ => true
  let F := physicalLogWeight x y W ξ
  let outer := fun t : ↥(W \ V) → Bool => exteriorSpins (V:=V) (W:=W) ξ t
  let c := fun t => Real.exp (omittedBonds x y V W (outer t))
  have split (g : (W → Bool) → ℝ) :
      (∑ b, g b) = ∑ t : ↥(W \ V) → Bool, ∑ a : V → Bool, g (mergeSpins a t) := by
    rw [← (spinSplit h).sum_comp g, Fintype.sum_prod_type, Finset.sum_comm]
    rfl
  have weights (a : V → Bool) (t : ↥(W \ V) → Bool) :
      Real.exp (F (mergeSpins a t)) =
        Real.exp (physicalLogWeight x y V (outer t) a) * c t := by
    dsimp only [F,c,outer]
    rw [boundary_energy_decomposition h, Real.exp_add]
  change (∑ b, ker x y V f (splice W ξ b) * boltzmann F b) =
    (∑ b, f (splice W ξ b) * boltzmann F b)
  simp only [boltzmann, ← mul_div_assoc, ← Finset.sum_div]
  apply congrArg (· / ∑ b, Real.exp (F b))
  rw [split, split (fun b => f (splice W ξ b) * Real.exp (F b))]
  apply Finset.sum_congr rfl
  intro t _
  simp_rw [spliced_merge h, ker_splice, weights, ← mul_assoc, ← Finset.sum_mul]
  rw [← Finset.mul_sum]
  exact congrArg (· * c t) (ker_eq x y V f (outer t))

def Cylinder (f : FunctionOnSpins) : Prop :=
  ∃ V : Finset LatticeSite, ∃ g : (V → Bool) → ℝ, ∀ σ, f σ = g (localSpins V σ)

theorem cylinder_of_support {f : FunctionOnSpins} (V : Finset LatticeSite)
    (hf : ∀ σ ξ, (∀ i ∈ V, σ i = ξ i) → f σ = f ξ) : Cylinder f := by
  refine ⟨V, fun a => f (splice V (fun _ => true) a), ?_⟩
  intro σ
  apply hf
  intro i hi
  simp [splice, localSpins, hi]

theorem Cylinder.ker {f : FunctionOnSpins} (hf : Cylinder f)
    (x y : ℝ) (V : Finset LatticeSite) : Cylinder (Plus.ker x y V f) := by
  obtain ⟨S, g, hS⟩ := hf
  let H := horizontalBondAnchors V
  let U := verticalBondAnchors V
  let P := H ∪ H.image rightSite
  let Q := U ∪ U.image upperSite
  apply cylinder_of_support (S ∪ (P ∪ Q))
  intro σ ξ he
  have hs (a : V → Bool) (i : LatticeSite) (hi : i ∈ S ∪ (P ∪ Q)) :
      splice V σ a i = splice V ξ a i := by
    by_cases h : i ∈ V <;> simp [splice, h, he i hi]
  have hF (a : V → Bool) : f (splice V σ a) = f (splice V ξ a) := by
    rw [hS, hS]
    apply congrArg g
    funext i
    exact hs a i (Finset.mem_union_left _ i.property)
  have hE (a : V → Bool) :
      finiteLocalEnergy x y V (splice V σ a) = finiteLocalEnergy x y V (splice V ξ a) := by
    have hP {j} (h : j ∈ P) := hs a j (Finset.mem_union_right _ (Finset.mem_union_left _ h))
    have hQ {j} (h : j ∈ Q) := hs a j (Finset.mem_union_right _ (Finset.mem_union_right _ h))
    unfold finiteLocalEnergy
    congr 2
    · apply Finset.sum_congr rfl
      intro i hi
      have h1 := hP (Finset.mem_union_left _ hi)
      have h2 := hP (Finset.mem_union_right _ (Finset.mem_image_of_mem rightSite hi))
      simp only [rightSite] at h2
      simp only [spin, h1, h2]
    · apply Finset.sum_congr rfl
      intro i hi
      have h1 := hQ (Finset.mem_union_left _ hi)
      have h2 := hQ (Finset.mem_union_right _ (Finset.mem_image_of_mem upperSite hi))
      simp only [upperSite] at h2
      simp only [spin, h1, h2]
  simp only [Plus.ker, conditionalWeight, hF, hE]

theorem cylinder_converges {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (V : Finset LatticeSite) (f : (V → Bool) → ℝ) :
    Tendsto (fun n => extMean x y (squareBox n) (fun σ => f (localSpins V σ)))
      atTop (𝓝 (law x y V f)) :=
  finite_law_limit hx hy V f

theorem plus_pair_limit {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (v : LatticeSite) :
    Tendsto (finiteTwoSpin x y v) atTop (𝓝 (law x y (pairSupport v) (pairTest v))) := by
  have h := finite_law_limit hx hy (pairSupport v) (pairTest v)
  simp_rw [finite_pair_test] at h
  exact h

theorem plus_mean_limit {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ∃ m : ℝ, 0 ≤ m ∧ Tendsto (External.plusMean x y) atTop (𝓝 m) := by
  let V := squareBox 0
  let i : V := ⟨0, square_origin _⟩
  have hm := finite_law_limit hx hy V (localSpin i)
  simp_rw [finite_spin_mean] at hm
  change Tendsto (External.plusMean x y) atTop _ at hm
  refine ⟨_, ?_, hm⟩
  apply ge_of_tendsto hm
  apply Eventually.of_forall
  intro n
  let j : squareBox n := ⟨0, square_origin _⟩
  have h := physical_boundary_order hx hy
    (show (fun _ : LatticeSite => false) ≤ (fun _ => true) from fun _ => Bool.false_le _)
    (localSpin j) (localSpin_monotone _)
  change boundaryMean x y (squareBox n) (fun _ => false) (localSpin j) ≤
    boundaryMean x y (squareBox n) (fun _ => true) (localSpin j) at h
  rw [minus_boundaryMean] at h
  have e : (fun a => localSpin j (Gibbs.flip a)) = -(localSpin j) := by
    funext a
    cases ha : a j <;> simp [localSpin, Gibbs.flip, ha]
  rw [e] at h
  change 0 ≤ plusCoordinate x y (squareBox n) 0
  rw [plus_coordinate_inside x y _ (square_origin n)]
  simp only [boundaryMean, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib] at h ⊢
  linarith

end
end LinIsing.UISDC.RealSpin.Plus
