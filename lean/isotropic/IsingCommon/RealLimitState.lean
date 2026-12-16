import IsingCommon.RealFiniteDLR
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-! The limiting state is obtained from the actual finite-square probability
laws. Compactness only selects a measure realizing the limiting functional:
expectations of every cylinder converge along the *full* sequence. -/
namespace LinIsing.UISDC.RealSpin.Plus
noncomputable section
open Gibbs EnergyField External BoundaryJets.Physical Filter Set MeasureTheory
open scoped BigOperators Topology

def boxPMF (x y : ℝ) (n : ℕ) : PMF (squareBox n → Bool) :=
  PMF.ofFintype (fun a => ENNReal.ofReal (conditionalWeight x y (squareBox n) (fun _ => true) a)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ => (conditional_unit x y _ _ a).1)]
    have h : ∑ a, conditionalWeight x y (squareBox n) (fun _ => true) a = 1 :=
      boltzmann_total (physicalLogWeight x y (squareBox n) (fun _ => true))
    rw [h, ENNReal.ofReal_one])

def boxMeasure (x y : ℝ) (n : ℕ) : ProbabilityMeasure Configuration :=
  ⟨(boxPMF x y n).toMeasure.map (fillBox true n),
    (Measure.isProbabilityMeasure_map_iff (measurable_of_countable _).aemeasurable).mpr inferInstance⟩

theorem Cylinder.cont {f : FunctionOnSpins} (hf : Cylinder f) : Continuous f := by
  obtain ⟨V,g,hg⟩ := hf
  rw [funext hg]
  exact (continuous_of_discreteTopology (f:=g)).comp
    (continuous_pi (fun i : V => continuous_apply i.val))

theorem boxMeasure_integral (x y : ℝ) (n : ℕ) {f : FunctionOnSpins} (hf : Cylinder f) :
    (∫ σ, f σ ∂(boxMeasure x y n : Measure Configuration)) = extMean x y (squareBox n) f := by
  change (∫ σ, f σ ∂((boxPMF x y n).toMeasure.map (fillBox true n))) = _
  rw [integral_map (measurable_of_countable _).aemeasurable hf.cont.aestronglyMeasurable,
    PMF.integral_eq_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [boxPMF, PMF.ofFintype_apply, ENNReal.toReal_ofReal (conditional_unit x y _ _ a).1,
    smul_eq_mul, mul_comm]
  rfl

def Realizes (x y : ℝ) (μ : Measure Configuration) : Prop :=
  ∀ f : FunctionOnSpins, Cylinder f →
    Tendsto (fun n => extMean x y (squareBox n) f) atTop (𝓝 (∫ σ, f σ ∂μ))

theorem state_exists {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ∃ μ : Measure Configuration, IsProbabilityMeasure μ ∧ Realizes x y μ := by
  let ν := boxMeasure x y
  obtain ⟨μ, hμ⟩ := exists_clusterPt_of_compactSpace (map ν atTop)
  let _ : NeBot (𝓝 μ ⊓ map ν atTop) := hμ
  refine ⟨μ, inferInstance, ?_⟩
  intro f hf
  let F := BoundedContinuousFunction.mkOfCompact (⟨f, hf.cont⟩ : C(Configuration, ℝ))
  let H := fun ρ : ProbabilityMeasure Configuration => ∫ σ, f σ ∂(ρ : Measure Configuration)
  have hc : Continuous H := ProbabilityMeasure.continuous_integral_boundedContinuousFunction F
  have hl : ∃ c, Tendsto (fun n => extMean x y (squareBox n) f) atTop (𝓝 c) := by
    obtain ⟨V,g,hg⟩ := hf
    rw [funext hg]
    exact ⟨_, cylinder_converges hx hy V g⟩
  obtain ⟨c,hc'⟩ := hl
  have hν : Tendsto H (map ν atTop) (𝓝 c) := by
    rw [tendsto_map'_iff]
    exact hc'.congr' (Eventually.of_forall fun n => (boxMeasure_integral x y n hf).symm)
  have he : H μ = c := tendsto_nhds_unique
    ((hc.tendsto μ).mono_left (show 𝓝 μ ⊓ map ν atTop ≤ 𝓝 μ from inf_le_left))
    (hν.mono_left inf_le_right)
  change Tendsto _ atTop (𝓝 (H μ))
  rw [he]
  exact hc'

theorem Realizes.cylinder {x y : ℝ} {μ : Measure Configuration} (hμ : Realizes x y μ)
    (V : Finset LatticeSite) (g : (V → Bool) → ℝ) :
    Tendsto (fun n => finiteLaw x y V true n g) atTop (𝓝 (∫ σ, g (localSpins V σ) ∂μ)) :=
  hμ (fun σ => g (localSpins V σ)) ⟨V,g,fun _ => rfl⟩

theorem Realizes.integral_ker {x y : ℝ} {μ : Measure Configuration} (hμ : Realizes x y μ)
    (V : Finset LatticeSite) {f : FunctionOnSpins} (hf : Cylinder f) :
    (∫ σ, f σ ∂μ) = ∫ σ, ker x y V f σ ∂μ := by
  apply tendsto_nhds_unique (hμ f hf)
  exact (hμ _ (hf.ker x y V)).congr' ((finite_in_box V).mono fun _ hn => extMean_ker x y hn f)

end
end LinIsing.UISDC.RealSpin.Plus
