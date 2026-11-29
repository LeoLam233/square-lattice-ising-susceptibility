import IsingCommon.UISDCFullDLR
import IsingCommon.UISDCGibbsSeries
import IsingCommon.UISDCMixedSeries
import IsingCommon.UISDCCompleteRealAngular

/-! Physical form factors and their finite-plus thermodynamic interpretation
on both real phases, with the published homogeneous-state seed explicit. -/
noncomputable section
namespace LinIsing.UISDC
open MeasureTheory Set Filter BoundaryJets.Physical
open scoped Topology BigOperators

theorem magnetization_square_nonneg (phase : Phase) {x y : ℝ} (h : realPhase phase x y) :
    0≤realSquaredMagnetization phase (External.realP x y) := by
  cases phase with
  | high => exact le_rfl
  | low =>
    have hp : 1<External.realP x y := h.2.2
    exact Real.rpow_nonneg (sub_nonneg.mpr (inv_lt_one_of_one_lt₀ (one_lt_pow₀ hp (by decide : 2≠0))).le) _

theorem physical_real_identification (input : External.publishedONGP) (phase : Phase) {x y : ℝ}
    (h : realPhase phase x y) :
    (∀ v,Tendsto (finiteTwoSpin x y v) atTop (𝓝 (realTwoSpin x y v))) ∧
    Summable (fun v=>|realConnected phase x y v|) ∧
    susceptibility phase ((x:ℂ),(y:ℂ))=((∑' v,realConnected phase x y v:ℝ):ℂ) := by
  obtain ⟨μ, hs, hc⟩ : ∃ μ : Measure External.Configuration,
      (∀ v, HasSum (fun k : ℕ => External.realPrefix phase (External.realP x y) *
        External.publishedSiteParticle x y v (particleIndex phase k)) (Gibbs.connectedValue phase x y μ v)) ∧
      (∀ v, Tendsto (finiteTwoSpin x y v) atTop (𝓝 (External.correlation μ v))) := by
    cases phase with
    | high =>
      obtain ⟨μ, hμ, _⟩ := Gibbs.high_dlr_unique input x y h
      have hsite := Gibbs.high_dlr_sites input x y h μ hμ.1 hμ.2
      exact ⟨μ, fun v => by
        simpa only [Gibbs.connectedValue, realSquaredMagnetization, sub_zero] using (hsite v).2,
        fun v => (hsite v).1⟩
    | low =>
      obtain ⟨μ, hg, hs, _, hbox⟩ := Gibbs.published_box_limit input .low h
      let : IsProbabilityMeasure μ := hg.1
      let M := Real.sqrt (realSquaredMagnetization .low (External.realP x y))
      have hM : Tendsto (External.plusMean x y) atTop (𝓝 M) := (input .low x y h).1
      have hsq : M ^ 2 = realSquaredMagnetization .low (External.realP x y) :=
        Real.sq_sqrt (magnetization_square_nonneg .low h)
      have hm := (Gibbs.represented_second_moment (μ := μ) hg.2.1 hbox).1.trans hsq.symm
      exact ⟨μ, hs, Gibbs.physical_plus_correlation h.1.le h.2.1.le (Real.sqrt_nonneg _) hM hg hm⟩
  have he (v : LatticeSite) : realTwoSpin x y v=External.correlation μ v := (hc v).limUnder_eq
  have hid : realConnected phase x y=Gibbs.connectedValue phase x y μ := by
    funext v
    unfold realConnected Gibbs.connectedValue
    rw [he]
    rfl
  obtain ⟨ha,hχ⟩ := Gibbs.homogeneous_susceptibility phase h hs
  refine ⟨fun v => (he v).symm ▸ hc v,?_,?_⟩
  · rw [hid]
    exact ha
  · rw [hid]
    exact hχ

/-- Theorem 2.1(ii), using the exact cited positive-real equilibrium expansion
and spontaneous magnetization. All comparisons with fixed plus boxes and all
statements on the complex coupling domains are proved above. -/
theorem physical_functions (input : External.publishedONGP) : Targets.physicalFunctionsTarget := by
  intro phase
  refine ⟨InteriorSite.susceptibility_differentiable phase,fun _ hK=>InteriorSite.physical_site_clause phase hK,
    fun a b _ hL hD=>InteriorSite.physical_mixed_series phase a b hL hD,?_⟩
  intro x y h
  obtain ⟨hc,ha,hχ⟩ := physical_real_identification input phase h
  exact ⟨hc,fun k => RealLattice.complete_real_angular phase h _ (Gibbs.particle_positive phase k),ha,hχ⟩

end LinIsing.UISDC
