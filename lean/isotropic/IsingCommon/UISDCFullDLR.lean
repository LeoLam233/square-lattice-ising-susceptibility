import IsingCommon.UISDCFullDLRTargets
import IsingCommon.UISDCGibbsMixture
import Mathlib.MeasureTheory.MeasurableSpace.Pi

/-! At zero spontaneous magnetization the plus-square limit gives every DLR law
on the full product configuration space. Section 4.3 then identifies the published
HT expansion with the correlations of this unique state. -/
noncomputable section
namespace LinIsing.UISDC.Gibbs
open Set Filter MeasureTheory BoundaryJets.Physical
open scoped Topology BigOperators

theorem homogeneousGibbs_iff_zeroFieldDLR (x y : ℝ) (μ : Measure External.Configuration) :
    External.homogeneousGibbs x y μ ↔ IsProbabilityMeasure μ ∧
      (∀ v : LatticeSite, MeasurePreserving
        (fun σ i => σ (i + v) : External.Configuration → External.Configuration) μ μ) ∧
      zeroFieldDLR x y μ := Iff.rfl

theorem dlr_local_expectation {x y : ℝ} {μ : Measure External.Configuration} [IsProbabilityMeasure μ] (hg : zeroFieldDLR x y μ)
    (V : Finset LatticeSite) (f : (V→Bool)→ℝ) :
    (∫ σ,f (localSpins V σ) ∂μ)=∫ ξ,∑ a,f a*External.conditionalWeight x y V ξ a ∂μ := by
  classical
  let I := fun (a : V→Bool) (σ : External.Configuration) => if localSpins V σ=a then (1:ℝ) else 0
  have hI (a : V→Bool) : Integrable (I a) μ := by
    let E := localSpins V ⁻¹' ({a} : Set (V→Bool))
    have he : MeasurableSet E := (measurable_local_spins V) (measurableSet_singleton a)
    have eq : I a=E.indicator (fun _ => (1:ℝ)) := by
      funext σ
      by_cases hh : localSpins V σ=a <;> simp [I,E,Set.indicator,hh]
    rw [eq]
    exact (integrable_const (μ:=μ) (1:ℝ)).indicator he
  have hf (σ) : f (localSpins V σ)=∑ a,f a*I a σ := by simp [I,mul_ite,eq_comm]
  simp_rw [hf]
  rw [integral_finsetSum _ (fun a _ => (hI a).const_mul _),
    integral_finsetSum _ (fun a _ => (conditional_integrable x y V a).const_mul _)]
  apply Finset.sum_congr rfl
  intro a _
  rw [integral_const_mul,integral_const_mul]
  congr 1
  change (∫ σ,(if (fun i : V => σ i)=a then (1:ℝ) else 0) ∂μ)=_
  simpa only [Measure.restrict_univ] using hg V a univ MeasurableSet.univ (by simp)

theorem dlr_sandwich {x y : ℝ} (hx : 0≤x) (hy : 0≤y)
    {μ : Measure External.Configuration} [IsProbabilityMeasure μ] (hg : zeroFieldDLR x y μ)
    (V : Finset LatticeSite) (f : (V→Bool)→ℝ) (hf : Monotone f) :
    boundaryMean x y V (fun _ => false) f≤∫ σ,f (localSpins V σ) ∂μ ∧
    (∫ σ,f (localSpins V σ) ∂μ)≤boundaryMean x y V (fun _ => true) f := by
  rw [dlr_local_expectation hg V f]
  have hi : Integrable (fun ξ => ∑ a,f a*External.conditionalWeight x y V ξ a) μ :=
    integrable_finsetSum _ (fun a _ => (conditional_integrable x y V a).const_mul _)
  have hleft (ξ : External.Configuration) := physical_boundary_order hx hy (show (fun _ => false)≤ξ from fun i => Bool.false_le _) f hf
  have hright (ξ : External.Configuration) := physical_boundary_order hx hy (show ξ≤(fun _ => true) from fun i => Bool.le_true _) f hf
  unfold boundaryMean
  exact ⟨by simpa only [integral_const,probReal_univ,one_smul] using integral_mono (integrable_const _) hi hleft,
    by simpa only [integral_const,probReal_univ,one_smul] using integral_mono hi (integrable_const _) hright⟩

theorem dlr_finite_comparison {x y : ℝ} (hx : 0≤x) (hy : 0≤y)
    {μ : Measure External.Configuration} [IsProbabilityMeasure μ] (hg : zeroFieldDLR x y μ)
    (V : Finset LatticeSite) (f : (V→Bool)→ℝ) (hf : Monotone f) :
    ∀ᶠ L : ℕ in atTop,finiteLaw x y V false L f≤ infiniteLaw μ V f ∧ infiniteLaw μ V f≤finiteLaw x y V true L f := by
  filter_upwards [finite_in_box V] with L hL
  let h := fun b : squareBox L→Bool => f (innerSpins hL b)
  have hm : Monotone h := fun a b hab => hf (fun i => hab ⟨i,hL i.property⟩)
  have he (t : Bool) : finiteLaw x y V t L f=boundaryMean x y (squareBox L) (fun _ => t) h := by
    apply congrArg (boundaryMean x y (squareBox L) (fun _ => t))
    funext a
    apply congrArg f
    funext i
    simp [localSpins,fillBox,External.splice,innerSpins,hL i.property]
  rw [he false,he true]
  exact dlr_sandwich hx hy hg (squareBox L) h hm

theorem dlr_local_limit {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hM : Tendsto (External.plusMean x y) atTop (𝓝 0))
    {μ : Measure External.Configuration} [IsProbabilityMeasure μ]
    (hg : zeroFieldDLR x y μ) (V : Finset LatticeSite) (f : (V → Bool) → ℝ) :
    Tendsto (fun L => finiteLaw x y V true L f) atTop (𝓝 (infiniteLaw μ V f)) := by
  apply cylinder_limit_of_order (infiniteLaw μ V) (finiteLaw x y V true) _ _ f
  · intro i
    have hp : Tendsto (fun L => finiteLaw x y V true L (localSpin i)) atTop (𝓝 0) := by
      simpa only [finite_spin_mean] using coordinate_mean_limit hx hy hM i
    have hn : Tendsto (fun L => finiteLaw x y V false L (localSpin i)) atTop (𝓝 0) := by
      simpa only [minus_finite_spin_mean, neg_zero] using (coordinate_mean_limit hx hy hM i).neg
    have bounds := dlr_finite_comparison hx hy hg V (localSpin i) (localSpin_monotone i)
    have equal : infiniteLaw μ V (localSpin i) = 0 := le_antisymm
      (ge_of_tendsto hp (bounds.mono fun _ h => h.2))
      (le_of_tendsto hn (bounds.mono fun _ h => h.1))
    rw [equal]
    exact hp
  · exact Or.inl (fun g hg' => (dlr_finite_comparison hx hy hg V g hg').mono fun _ h => h.2)

theorem all_dlr_same_local_law {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hM : Tendsto (External.plusMean x y) atTop (𝓝 0))
    {μ ν : Measure External.Configuration} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : zeroFieldDLR x y μ) (hν : zeroFieldDLR x y ν)
    (V : Finset LatticeSite) (f : (V → Bool) → ℝ) :
    infiniteLaw μ V f = infiniteLaw ν V f :=
  tendsto_nhds_unique (dlr_local_limit hx hy hM hμ V f) (dlr_local_limit hx hy hM hν V f)

theorem eq_of_local_laws {μ ν : Measure External.Configuration}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ (V : Finset LatticeSite) (f : (V → Bool) → ℝ),
      infiniteLaw μ V f = infiniteLaw ν V f) : μ = ν := by
  classical
  let C : Set (Set External.Configuration) := {E | ∃ (V : Finset LatticeSite)
    (A : Set (V → Bool)), E = localSpins V ⁻¹' A}
  have hgen : (MeasurableSpace.pi : MeasurableSpace External.Configuration) =
      MeasurableSpace.generateFrom C := by
    apply le_antisymm
    · rw [MeasurableSpace.pi_eq_generateFrom_projections]
      apply MeasurableSpace.generateFrom_le
      rintro _ ⟨i, A, _, rfl⟩
      apply MeasurableSpace.measurableSet_generateFrom
      exact ⟨{i}, {e | e ⟨i, by simp⟩ ∈ A}, rfl⟩
    · apply MeasurableSpace.generateFrom_le
      rintro _ ⟨V, A, rfl⟩
      exact (measurable_local_spins V) (Set.to_countable A).measurableSet
  have hpi : IsPiSystem C := by
    rintro _ ⟨V, A, rfl⟩ _ ⟨W, B, rfl⟩ _
    let left (v : (V ∪ W : Finset LatticeSite) → Bool) (i : V) := v ⟨i, Finset.mem_union_left _ i.property⟩
    let right (v : (V ∪ W : Finset LatticeSite) → Bool) (i : W) := v ⟨i, Finset.mem_union_right _ i.property⟩
    exact ⟨V ∪ W, left ⁻¹' A ∩ right ⁻¹' B, rfl⟩
  refine ext_of_generate_finite C hgen hpi ?_ (by simp)
  rintro _ ⟨V, S, rfl⟩
  have hm := measurable_local_spins V
  have hS : MeasurableSet S := (Set.to_countable S).measurableSet
  have hv (m : Measure External.Configuration) [IsProbabilityMeasure m] :
      infiniteLaw m V (S.indicator (fun _ => (1:ℝ))) = (m (localSpins V ⁻¹' S)).toReal := by
    change (∫ σ, S.indicator (fun _ => (1:ℝ)) (localSpins V σ) ∂m) = _
    have hi : (fun σ => S.indicator (fun _ => (1:ℝ)) (localSpins V σ)) =
        (localSpins V ⁻¹' S).indicator (fun _ => (1:ℝ)) := by
      funext σ
      by_cases hs : localSpins V σ ∈ S <;> simp [Set.indicator, hs]
    rw [hi, integral_indicator (hm hS)]
    simp [measureReal_def]
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ _) (measure_ne_top ν _)).mp
    ((hv μ).symm.trans ((h V _).trans (hv ν)))

/-- Equality as measures, after identifying every finite cylinder with its plus-square limit. -/
theorem zero_magnetization_unique : zeroMagnetizationDLRTarget := by
  intro x y hx hy hM μ ν hprobμ hprobν hμ hν
  let : IsProbabilityMeasure μ := hprobμ
  let : IsProbabilityMeasure ν := hprobν
  exact eq_of_local_laws (all_dlr_same_local_law hx hy hM hμ hν)

/-- The HT instance uses ONGP's vanishing magnetization and its one homogeneous
equilibrium state as an existence witness. -/
theorem high_dlr_unique : highDLRTarget := by
  intro input x y h
  obtain ⟨hM, μ, hμ, _⟩ := input .high x y h
  obtain ⟨hprob, _, hDLR⟩ := (homogeneousGibbs_iff_zeroFieldDLR x y μ).mp hμ
  have hM0 : Tendsto (External.plusMean x y) atTop (𝓝 0) := by
    simpa only [realSquaredMagnetization, Real.sqrt_zero] using hM
  refine ⟨μ, ⟨hprob, hDLR⟩, ?_⟩
  rintro ν ⟨hprobν, hν⟩
  exact zero_magnetization_unique x y h.1.le h.2.1.le hM0 ν μ hprobν hprob hν hDLR

/-- The HT correlations of any candidate Gibbs measure are the limits of the
actual plus squares and satisfy the ONGP expansion at every site. -/
theorem high_dlr_sites : highDLRSiteTarget := by
  intro input x y h μ hprob hμ v
  let : IsProbabilityMeasure μ := hprob
  obtain ⟨hM, ν, hν, hseries⟩ := input .high x y h
  have hM0 : Tendsto (External.plusMean x y) atTop (𝓝 0) := by
    simpa only [realSquaredMagnetization, Real.sqrt_zero] using hM
  have hlimit := dlr_local_limit h.1.le h.2.1.le hM0 hμ (pairSupport v) (pairTest v)
  simp_rw [finite_pair_test] at hlimit
  have hstate := (high_dlr_unique input x y h).unique ⟨hprob, hμ⟩ ⟨hν.1, hν.2.2⟩
  have hseed := hseries v
  rw [← hstate] at hseed
  exact ⟨hlimit, by simpa only [realSquaredMagnetization, sub_zero] using hseed⟩

end LinIsing.UISDC.Gibbs
