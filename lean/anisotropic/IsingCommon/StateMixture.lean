import IsingCommon.StatePairs

/-! A single mixing weight for every local observable of every homogeneous DLR law. The pair result is used here only to obtain the saturated second moment. -/

namespace LinIsing.UISDC.RealSpin.Equality
noncomputable section
open RealPlane BoundaryJets.Physical Graph Two Gibbs Filter External MeasureTheory Edges
open scoped BigOperators Topology
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

open Plus Set
variable {q : Phase} {x y : ℝ} {μ : Measure Configuration}

def magnet (q : Phase) (x y : ℝ) := Real.sqrt (realSquaredMagnetization q (realP x y))

theorem plus_order (h : realPhase q x y) :
    Tendsto (External.plusMean x y) atTop (𝓝 (magnet q x y)) :=
  (RealSpin.real_spin_identification q x y h).1

theorem all_second (h : realPhase q x y) [IsProbabilityMeasure μ]
    (hg : homogeneousGibbs x y μ) :
    (∫ σ,(magnetizationVector hg.2.1 σ)^2 ∂μ)=(magnet q x y)^2 := by
  obtain ⟨ν,hν,_,_,ht⟩:=published_box_limit RealSpin.real_spin_identification q h
  let _:=hν.1
  refine (represented_second_moment hg.2.1 ?_).1
  rw [magnet,Real.sq_sqrt (magnetization_square_nonneg q h)]
  apply ht.congr'
  filter_upwards with n
  change _=(∫ σ,spin σ (0,0)*boxAverage n σ ∂μ)
  rw [box_correlation,box_correlation]
  simp_rw [all_homogeneous_pairs h hν,all_homogeneous_pairs h hg]

theorem level_limit {M : ℝ} (hx : 0≤x) (hy : 0≤y)
    (hM : Tendsto (External.plusMean x y) atTop (𝓝 M))
    [IsProbabilityMeasure μ] (hg : homogeneousGibbs x y μ)
    {m : Configuration→ℝ} (hmB : Measurable m) (hm : m=ᵐ[μ] magnetizationVector hg.2.1)
    (ht : ∀ (V : Finset Λ) (σ ξ : Configuration),(∀ i∉V,σ i=ξ i)→m σ=m ξ)
    {S : Set ℝ} (hS : MeasurableSet S) (s : Bool)
    (hvalue : m=ᵐ[μ.restrict (m ⁻¹' S)] (fun _ => (if s then M else -M)))
    (V : Finset Λ) (f : Obs V) :
    Tendsto (fun L => μ.real (m ⁻¹' S)*finiteLaw x y V s L f) atTop
      (𝓝 (∫ σ in m ⁻¹' S,f (localSpins V σ) ∂μ)) := by
  let E := m ⁻¹' S
  by_cases he : μ E=0
  · have hz : μ.restrict E=0 := Measure.restrict_eq_zero.mpr he
    change Tendsto (fun L : ℕ => (μ E).toReal*finiteLaw x y V s L f) atTop
      (𝓝 (∫ σ,f (localSpins V σ) ∂(μ.restrict E)))
    rw [he,hz]
    simp
  · have hg' := conditioned_gibbs hg hmB (representative_invariant hg.2.1 hm) ht hS he
    let ν := conditioned μ E
    let _ : IsProbabilityMeasure ν := hg'.1
    have h := physical_local_limit (ν:=ν) hx hy hM hg' s (level_means hg.2.1 hmB hm hS he _ hvalue) V f
    have hh := h.const_mul (μ.real E)
    have heq : μ.real E*(infiniteLaw ν V f)=(∫ σ in E,f (localSpins V σ) ∂μ) := by
      change μ.real E*(∫ σ,f (localSpins V σ) ∂(conditioned μ E))=_
      rw [conditioned,integral_smul_measure,measureReal_def,smul_eq_mul,ENNReal.toReal_inv,←mul_assoc,
        mul_inv_cancel₀ (ENNReal.toReal_pos he (measure_ne_top μ E)).ne',one_mul]
    rw [←heq]
    exact hh

def Mixture (x y : ℝ) (μ : Measure Configuration) (t : ℝ) : Prop :=
  ∀ (V : Finset Λ) (f : Obs V),Tendsto (fun n=>
    t*finiteLaw x y V true n f+(1-t)*finiteLaw x y V false n f) atTop
    (𝓝 (∫ σ,f (localSpins V σ) ∂μ))

theorem all_locals (h : realPhase q x y) (hg : homogeneousGibbs x y μ) :
    ∃ t∈Icc (0:ℝ) 1, Mixture x y μ t := by
  let _:=hg.1
  let M:=magnet q x y
  have hM:=plus_order h
  obtain ⟨m,hmB,hm,ht,hsat⟩ := saturated_magnetization h.1.le h.2.1.le
    (Real.sqrt_nonneg _) hM hg (all_second h hg)
  let S : Set ℝ := {M}
  let E := m ⁻¹' S
  have hS : MeasurableSet S := measurableSet_singleton _
  have hE : MeasurableSet E := hmB hS
  have h₁ : m=ᵐ[μ.restrict E] (fun _ => M) := (ae_restrict_mem hE).mono (fun _ h => h)
  have h₂ : m=ᵐ[μ.restrict (m ⁻¹' Sᶜ)] (fun _ => -M) := by
    filter_upwards [ae_restrict_mem (hmB hS.compl),ae_restrict_of_ae hsat] with σ hne hs
    change m σ≠M at hne
    change |m σ|=M at hs
    by_cases hz : 0≤m σ
    · rw [abs_of_nonneg hz] at hs
      exact (hne hs).elim
    · rw [abs_of_neg (lt_of_not_ge hz)] at hs
      linarith
  have hmass := probReal_add_probReal_compl (μ:=μ) hE
  refine ⟨μ.real E,⟨measureReal_nonneg,by linarith [show 0≤μ.real Eᶜ from measureReal_nonneg]⟩,?_⟩
  intro V f
  have hp := level_limit h.1.le h.2.1.le hM hg hmB hm ht hS true h₁ V f
  have hn := level_limit h.1.le h.2.1.le hM hg hmB hm ht hS.compl false h₂ V f
  rw [show 1-μ.real E=μ.real Eᶜ by linarith,←integral_add_compl hE (integrable_cylinder μ V f)]
  exact hp.add hn

end
end LinIsing.UISDC.RealSpin.Equality

