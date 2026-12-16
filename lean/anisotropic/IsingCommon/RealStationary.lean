import IsingCommon.RealLimitDLR
import IsingCommon.RealPlusCluster
import IsingCommon.UISDCGibbsTranslation
import IsingCommon.UISDCGibbsShiftBoxes

/-! Translation invariance is derived by applying boundary order to each
shift and its inverse, then using the monotone decomposition of arbitrary
cylinder functions. -/
namespace LinIsing.UISDC.RealSpin.Plus
noncomputable section
open Gibbs External BoundaryJets.Physical Filter Set MeasureTheory
open scoped BigOperators Topology

theorem Cylinder.shift {f : FunctionOnSpins} (hf : Cylinder f) (v : LatticeSite) :
    Cylinder (fun σ => f (latticeShift v σ)) := by
  obtain ⟨V,g,hg⟩ := hf
  exact ⟨move v V, fun a => g ((moveSpins v V).symm a), fun σ => hg (latticeShift v σ)⟩

theorem move_ext (x y : ℝ) (v : LatticeSite) (D : Finset LatticeSite) (f : FunctionOnSpins) :
    extMean x y (move v D) (fun σ => f (latticeShift v σ)) = extMean x y D f := by
  let ξ : Configuration := fun _ => true
  let g := fun a => f (latticeShift v (splice (move v D) (moveExterior v ξ) a))
  have he (a : D → Bool) : g (moveSpins v D a) = f (splice D ξ a) := by
    apply congrArg f
    funext i
    exact moving_splice v D ξ a i
  change boundaryMean x y (move v D) (moveExterior v ξ) g = _
  rw [moving_mean]
  simp_rw [he]
  rfl

variable {x y : ℝ} {μ : Measure Configuration} [IsProbabilityMeasure μ]

theorem Realizes.shift_upper (hx : 0 ≤ x) (hy : 0 ≤ y) (hμ : Realizes x y μ)
    {f : FunctionOnSpins} (hf : Cylinder f) (hm : Monotone f) (v : LatticeSite) :
    (∫ σ, f (latticeShift v σ) ∂μ) ≤ ∫ σ, f σ ∂μ := by
  apply ge_of_tendsto (hμ f hf)
  obtain ⟨D,g,hg⟩ := hf
  filter_upwards [finite_in_box D] with n hn
  let W := move v (squareBox n)
  let F := fun a => f (latticeShift v (splice W (fun _ => true) a))
  have hF : Monotone F := by
    intro a b hab
    apply hm
    intro i
    by_cases hi : i+v ∈ W
    · simpa only [latticeShift, splice, dite_eq_left hi] using hab ⟨i+v,hi⟩
    · simp only [latticeShift, splice, dite_eq_right hi, le_refl]
  have he (σ : Configuration) : f (latticeShift v σ) = F (localSpins W σ) := by
    dsimp only [F]
    rw [hg, hg]
    apply congrArg g
    funext i
    have hi : i.val + v ∈ W := in_move.mpr (by simpa using hn i.property)
    simp [latticeShift, localSpins, splice, hi]
  rw [← move_ext x y v (squareBox n) f]
  conv_lhs => arg 2; ext σ; rw [he]
  exact (dlr_sandwich hx hy hμ.dlr W F hF).2

theorem Realizes.shift_eq (hx : 0 ≤ x) (hy : 0 ≤ y) (hμ : Realizes x y μ)
    {f : FunctionOnSpins} (hf : Cylinder f) (hm : Monotone f) (v : LatticeSite) :
    (∫ σ, f (latticeShift v σ) ∂μ) = ∫ σ, f σ ∂μ := by
  apply le_antisymm (hμ.shift_upper hx hy hf hm v)
  have h := hμ.shift_upper hx hy (hf.shift v)
    (fun _ _ hab => hm (fun i => hab (i+v))) (-v)
  have e (σ) : latticeShift v (latticeShift (-v) σ) = σ := by
    funext i
    simp [latticeShift]
  simpa only [e] using h

theorem Realizes.stationary (hx : 0 ≤ x) (hy : 0 ≤ y) (hμ : Realizes x y μ) :
    invariantLaw μ := by
  intro v
  have ht : Measurable (latticeShift v) :=
    Measurable.of_eval (fun i => measurable_pi_apply (i+v))
  let ν := μ.map (latticeShift v)
  let _ : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff ht.aemeasurable).mpr inferInstance
  refine ⟨ht, eq_of_local_laws (μ:=ν) (ν:=μ) ?_⟩
  intro V g
  have he (k : (V → Bool) → ℝ) (hk : Monotone k) :
      infiniteLaw ν V k = infiniteLaw μ V k := by
    change (∫ σ, k (localSpins V σ) ∂(μ.map (latticeShift v))) = _
    rw [integral_map ht.aemeasurable (integrable_cylinder ν V k).aestronglyMeasurable]
    exact hμ.shift_eq hx hy (f:=fun σ => k (localSpins V σ)) ⟨V,k,fun _ => rfl⟩
      (fun _ _ hab => hk (fun i => hab i.val)) v
  obtain ⟨L,_,h₁,h₂⟩ := cylinder_monotone_comparisons V g
  have a := he _ h₁
  have b := he _ h₂
  rw [map_add, map_add] at a
  rw [map_sub, map_sub] at b
  linarith

theorem pair_cylinder (u v : LatticeSite) :
    Cylinder (fun σ => spin σ u * spin σ v) := by
  apply cylinder_of_support {u,v}
  intro σ ξ he
  simp only [spin, he u (by simp), he v (by simp)]

omit [IsProbabilityMeasure μ] in
theorem Realizes.pair_eq (hx : 0 ≤ x) (hy : 0 ≤ y) (hμ : Realizes x y μ) (v : LatticeSite) :
    correlation μ v = pair x y v := by
  have h := hμ _ (pair_cylinder 0 v)
  simp_rw [extMean_pair] at h
  exact tendsto_nhds_unique h (plus_pair_limit hx hy v)

theorem state_and_cluster {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ∃ μ : Measure Configuration, homogeneousGibbs x y μ ∧ Realizes x y μ ∧
      (∀ v, Tendsto (finiteTwoSpin x y v) atTop (𝓝 (correlation μ v))) ∧
      ∃ m : ℝ, 0 ≤ m ∧ Tendsto (External.plusMean x y) atTop (𝓝 m) ∧
        Tendsto (fun n : ℕ => correlation μ ((n:ℤ),0)) atTop (𝓝 (m^2)) := by
  obtain ⟨μ,hp,hμ⟩ := state_exists hx hy
  let _ := hp
  obtain ⟨m,hm,ht⟩ := plus_mean_limit hx hy
  refine ⟨μ, ⟨hp,hμ.stationary hx hy,hμ.dlr⟩, hμ,?_,m,hm,ht,?_⟩
  · intro v
    rw [hμ.pair_eq hx hy]
    exact plus_pair_limit hx hy v
  · simp_rw [hμ.pair_eq hx hy]
    exact cluster_axis hx hy ht

end
end LinIsing.UISDC.RealSpin.Plus
