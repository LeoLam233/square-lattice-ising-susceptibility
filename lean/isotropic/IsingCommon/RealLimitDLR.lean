import IsingCommon.RealLimitState

/-! The resampling identity on local observables implies the DLR equation on
*all* exterior events. We first pull back measurable sets by a fixed filling
of the test volume; after pullback, the Dynkin system is on the original
configuration space. -/
namespace LinIsing.UISDC.RealSpin.Plus
noncomputable section
open Gibbs External BoundaryJets.Physical Filter Set MeasureTheory
open scoped BigOperators Topology

def localEvents : Set (Set Configuration) :=
  {E | ∃ (V : Finset LatticeSite) (S : Set (V → Bool)), E = localSpins V ⁻¹' S}

theorem localEvents_pi : IsPiSystem localEvents := by
  rintro _ ⟨V,A,rfl⟩ _ ⟨W,B,rfl⟩ _
  let l (a : (V ∪ W : Finset LatticeSite) → Bool) (i : V) := a ⟨i, Finset.mem_union_left _ i.property⟩
  let r (a : (V ∪ W : Finset LatticeSite) → Bool) (i : W) := a ⟨i, Finset.mem_union_right _ i.property⟩
  exact ⟨V ∪ W, l ⁻¹' A ∩ r ⁻¹' B, rfl⟩

theorem localEvents_gen :
    (MeasurableSpace.pi : MeasurableSpace Configuration) = MeasurableSpace.generateFrom localEvents := by
  apply le_antisymm
  · rw [MeasurableSpace.pi_eq_generateFrom_projections]
    apply MeasurableSpace.generateFrom_le
    rintro _ ⟨i,A,_,rfl⟩
    apply MeasurableSpace.measurableSet_generateFrom
    exact ⟨{i},{e | e ⟨i,by simp⟩ ∈ A},rfl⟩
  · apply MeasurableSpace.generateFrom_le
    rintro _ ⟨V,A,rfl⟩
    exact (measurable_local_spins V) (Set.to_countable A).measurableSet

theorem extend_pullback {μ : Measure Configuration} {f g : FunctionOnSpins}
    (hf : Integrable f μ) (hg : Integrable g μ) {T : Configuration → Configuration}
    (hT : Measurable T)
    (he : ∀ E ∈ localEvents, (∫ σ in T ⁻¹' E, f σ ∂μ) = ∫ σ in T ⁻¹' E, g σ ∂μ) :
    ∀ E, MeasurableSet E → (∫ σ in T ⁻¹' E, f σ ∂μ) = ∫ σ in T ⁻¹' E, g σ ∂μ := by
  have htot : (∫ σ, f σ ∂μ) = ∫ σ, g σ ∂μ := by
    simpa using he univ ⟨∅,univ,(preimage_univ).symm⟩
  refine MeasurableSpace.induction_on_inter
    (C := fun E _ => (∫ σ in T ⁻¹' E, f σ ∂μ) = ∫ σ in T ⁻¹' E, g σ ∂μ)
    localEvents_gen localEvents_pi (by simp) he ?_ ?_
  · intro E hm ih
    rw [preimage_compl, setIntegral_compl (hT hm) hf, setIntegral_compl (hT hm) hg, htot, ih]
  · intro A hd hm ih
    have hd' : Pairwise (Function.onFun Disjoint (fun i => T ⁻¹' A i)) :=
      fun _ _ hij => Disjoint.preimage T (hd hij)
    have hm' : ∀ i, MeasurableSet (T ⁻¹' A i) := fun i => hT (hm i)
    rw [preimage_iUnion, integral_iUnion hm' hd' hf.integrableOn,
      integral_iUnion hm' hd' hg.integrableOn]
    exact tsum_congr ih

def hit (V : Finset LatticeSite) (a : V → Bool) : FunctionOnSpins :=
  fun σ => if localSpins V σ = a then 1 else 0

theorem local_of_splice (V : Finset LatticeSite) (σ : Configuration) (a : V → Bool) :
    localSpins V (splice V σ a) = a := by
  funext i
  simp [localSpins, splice, i.property]

theorem Realizes.dlr {x y : ℝ} {μ : Measure Configuration} [IsProbabilityMeasure μ]
    (hμ : Realizes x y μ) : zeroFieldDLR x y μ := by
  classical
  intro V a E hE hstable
  let T := fun σ => splice V σ a
  let g := fun σ => conditionalWeight x y V σ a
  have hm : Measurable T := measurable_splice V a
  have hf : Integrable (hit V a) μ :=
    integrable_cylinder μ V (fun b => if b = a then 1 else 0)
  have hi : Integrable g μ := conditional_integrable x y V a
  have hloc : ∀ A ∈ localEvents, (∫ σ in T ⁻¹' A, hit V a σ ∂μ) = ∫ σ in T ⁻¹' A, g σ ∂μ := by
    rintro _ ⟨W,S,rfl⟩
    let D := T ⁻¹' (localSpins W ⁻¹' S)
    have hD : MeasurableSet D := hm ((measurable_local_spins W) (Set.to_countable S).measurableSet)
    have hc : Cylinder (D.indicator (hit V a)) := by
      apply cylinder_of_support (V ∪ W)
      intro σ ξ he
      have hV : localSpins V σ = localSpins V ξ := by
        funext i
        exact he _ (Finset.mem_union_left _ i.property)
      have hW : localSpins W (T σ) = localSpins W (T ξ) := by
        funext i
        by_cases hv : i.val ∈ V <;>
          simp [localSpins,T,splice,hv,he i.val (Finset.mem_union_right _ i.property)]
      simp only [indicator,D,mem_preimage,hit,hV,hW]
    have hk : ker x y V (D.indicator (hit V a)) = D.indicator g := by
      funext σ
      have hev (b : V → Bool) : splice V σ b ∈ D ↔ σ ∈ D := by
        simp only [D,mem_preimage,T,splice_twice]
      by_cases hd : σ ∈ D
      · simp [ker, indicator, hev, hd, hit, local_of_splice, g]
      · simp [ker, indicator, hev, hd]
    have res := hμ.integral_ker V hc
    rw [hk, integral_indicator hD, integral_indicator hD] at res
    exact res
  have hpre : T ⁻¹' E = E := by
    ext σ
    have he (i) (h : i ∉ V) : T σ i = σ i := by simp [T, splice, h]
    exact ⟨fun h => hstable (T σ) h σ he, fun h => hstable σ h (T σ) (fun i h => (he i h).symm)⟩
  have h := extend_pullback hf hi hm hloc E hE
  rw [hpre] at h
  exact h

end
end LinIsing.UISDC.RealSpin.Plus
