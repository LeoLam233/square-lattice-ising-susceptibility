import IsingCommon.UISDCGibbsSaturation
import IsingCommon.UISDCGibbsCylinderLaws

/-! Combine the two magnetic events in the original homogeneous state.
All finite states use the true +/− pinned boundary conditions. A two-spin
observable is even, so both signs have the same finite-square answer. -/
noncomputable section
namespace LinIsing.UISDC.Gibbs
open Set Filter MeasureTheory BoundaryJets.Physical
open scoped Topology BigOperators

def pairSupport (v : LatticeSite) : Finset LatticeSite := {0,v}
def pairTest (v : LatticeSite) (a : pairSupport v→Bool) :=
  localSpin (⟨0,by simp [pairSupport]⟩ : pairSupport v) a * localSpin (⟨v,by simp [pairSupport]⟩ : pairSupport v) a

theorem pair_test (v : LatticeSite) (σ : External.Configuration) :
    pairTest v (localSpins (pairSupport v) σ)=External.spin σ 0*External.spin σ v := rfl

theorem finite_pair_test (s : Bool) (x y : ℝ) (v : LatticeSite) (L : ℕ) :
    finiteLaw x y (pairSupport v) s L (pairTest v)=finiteTwoSpin x y v L := by
  have hp : finiteLaw x y (pairSupport v) true L (pairTest v)=finiteTwoSpin x y v L := by
    change boundaryMean _ _ _ _ _=_
    rw [plus_boundaryMean]
    apply congrArg (isingExpectation (squareBox L) 1 x y (fun _ => 0))
    funext a
    change pairTest v (localSpins _ (External.splice _ (fun _ => true) a))=_
    rw [pair_test,plus_splice,plus_splice]
    rfl
  cases s with
  | true => exact hp
  | false =>
    rw [finite_spin_flip,←hp]
    apply congrArg (finiteLaw x y (pairSupport v) true L)
    funext a
    have h (i : pairSupport v) : localSpin i (flip a)= -localSpin i a := by cases hi : a i <;> simp [localSpin,flip,hi]
    simp only [pairTest,h,neg_mul_neg]

theorem level_means {μ : Measure External.Configuration} [IsProbabilityMeasure μ]
    (hi : invariantLaw μ) {m : External.Configuration→ℝ} (hmB : Measurable m)
    (hm : m=ᵐ[μ] magnetizationVector hi) {S : Set ℝ} (hS : MeasurableSet S)
    (hp : μ (m ⁻¹' S)≠0) (c : ℝ) (hc : m=ᵐ[μ.restrict (m ⁻¹' S)] (fun _ => c)) (v : LatticeSite) :
    (∫ σ,External.spin σ v ∂(conditioned μ (m ⁻¹' S)))=c := by
  rw [conditioned,integral_smul_measure,smul_eq_mul,physical_conditional_spin hi hmB hm hS,
    integral_congr_ae hc,setIntegral_const,smul_eq_mul,measureReal_def,ENNReal.toReal_inv]
  have h₀ := (ENNReal.toReal_pos hp (measure_ne_top μ _)).ne'
  rw [←mul_assoc,inv_mul_cancel₀ h₀,one_mul]

theorem level_pair_limit {x y M : ℝ} (hx : 0≤x) (hy : 0≤y) (hM : Tendsto (External.plusMean x y) atTop (𝓝 M))
    {μ : Measure External.Configuration} [IsProbabilityMeasure μ] (hg : External.homogeneousGibbs x y μ)
    {m : External.Configuration→ℝ} (hmB : Measurable m) (hm : m=ᵐ[μ] magnetizationVector hg.2.1)
    (ht : ∀ (V : Finset LatticeSite) (σ ξ : External.Configuration),(∀ i∉V,σ i=ξ i)→m σ=m ξ)
    {S : Set ℝ} (hS : MeasurableSet S) (s : Bool)
    (hvalue : m=ᵐ[μ.restrict (m ⁻¹' S)] (fun _ => (if s then M else -M))) (v : LatticeSite) :
    Tendsto (fun L => μ.real (m ⁻¹' S)*finiteTwoSpin x y v L) atTop
      (𝓝 (∫ σ in m ⁻¹' S,External.spin σ 0*External.spin σ v ∂μ)) := by
  let E := m ⁻¹' S
  by_cases he : μ E=0
  · have hz : μ.restrict E=0 := Measure.restrict_eq_zero.mpr he
    change Tendsto (fun L : ℕ => (μ E).toReal*finiteTwoSpin x y v L) atTop (𝓝 (∫ σ,External.spin σ 0*External.spin σ v ∂(μ.restrict E)))
    rw [he,hz]
    simp
  · have hg' := conditioned_gibbs hg hmB (representative_invariant hg.2.1 hm) ht hS he
    let ν := conditioned μ E
    let _ : IsProbabilityMeasure ν := hg'.1
    have h := physical_local_limit (ν:=ν) hx hy hM hg' s (level_means hg.2.1 hmB hm hS he _ hvalue)
      (pairSupport v) (pairTest v)
    simp_rw [finite_pair_test] at h
    have hh := h.const_mul (μ.real E)
    have heq : μ.real E*(infiniteLaw ν (pairSupport v) (pairTest v))=(∫ σ in E,External.spin σ 0*External.spin σ v ∂μ) := by
      change μ.real E*(∫ σ,External.spin σ 0*External.spin σ v ∂(conditioned μ E))=_
      rw [conditioned,integral_smul_measure,measureReal_def,smul_eq_mul,ENNReal.toReal_inv,←mul_assoc,
        mul_inv_cancel₀ (ENNReal.toReal_pos he (measure_ne_top μ E)).ne',one_mul]
    rw [←heq]
    exact hh

/-- Genuine thermodynamic limit in the finite boxes with all boundary spins
positive. The same formula handles the zero magnetization phase. -/
theorem physical_plus_correlation {x y M : ℝ} (hx : 0≤x) (hy : 0≤y) (hM₀ : 0≤M)
    (hM : Tendsto (External.plusMean x y) atTop (𝓝 M))
    {μ : Measure External.Configuration} [IsProbabilityMeasure μ] (hg : External.homogeneousGibbs x y μ)
    (hsecond : (∫ σ,(magnetizationVector hg.2.1 σ)^2 ∂μ)=M^2) (v : LatticeSite) :
    Tendsto (finiteTwoSpin x y v) atTop (𝓝 (External.correlation μ v)) := by
  obtain ⟨m,hmB,hm,ht,hsat⟩ := saturated_magnetization hx hy hM₀ hM hg hsecond
  let S : Set ℝ := {M}
  let E := m ⁻¹' S
  have hS : MeasurableSet S := measurableSet_singleton _
  have hE : MeasurableSet E := hmB hS
  have h₁ : m=ᵐ[μ.restrict E] (fun _ => M) := (ae_restrict_mem hE).mono (fun _ h => h)
  have h₂ : m=ᵐ[μ.restrict (m ⁻¹' Sᶜ)] (fun _ => -M) := by
    filter_upwards [ae_restrict_mem (hmB hS.compl),ae_restrict_of_ae hsat] with σ hne hs
    change m σ≠M at hne
    by_cases hz : 0≤m σ
    · rw [abs_of_nonneg hz] at hs
      exact (hne hs).elim
    · rw [abs_of_neg (lt_of_not_ge hz)] at hs
      linarith
  have hp := level_pair_limit hx hy hM hg hmB hm ht hS true h₁ v
  have hn := level_pair_limit hx hy hM hg hmB hm ht hS.compl false h₂ v
  have hmass := probReal_add_probReal_compl (μ:=μ) hE
  have hi := integral_add_compl hE (spin_pair_integrable μ 0 v)
  have hh := hp.add hn
  change Tendsto (fun L => μ.real E*finiteTwoSpin x y v L + μ.real Eᶜ*finiteTwoSpin x y v L) atTop
    (𝓝 ((∫ σ in E,External.spin σ 0*External.spin σ v ∂μ)+(∫ σ in Eᶜ,External.spin σ 0*External.spin σ v ∂μ))) at hh
  simp only [←add_mul,hmass,one_mul,hi] at hh
  exact hh

end LinIsing.UISDC.Gibbs
