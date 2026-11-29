import IsingCommon.ISOAngularMass
import IsingCommon.ISORadialPeriod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! The independent N−1 real angle measure on a local graph becomes a
specific additive Haar measure on its Euclidean zero-sum plane. Polar
coordinates then give the Vandermonde's actual angular factor and radius. -/
namespace LinIsing.ISO

noncomputable section
open MeasureTheory Set Filter
open scoped Topology BigOperators

def realTangentMap {m : ℕ} (v : Fin m → ℝ) : tangentPlane (m+1) :=
  ⟨WithLp.toLp 2 (Fin.snoc v (-∑ i, v i)), by
    change ∑ i, Fin.snoc v (-∑ j, v j) i = 0
    rw [Fin.sum_univ_castSucc]
    simp⟩

def realTangentLinearEquiv (m : ℕ) : (Fin m → ℝ) ≃ₗ[ℝ] tangentPlane (m+1) where
  toFun := realTangentMap
  invFun v i := (v : AnglesEuclidean (m+1)) i.castSucc
  left_inv v := by
    funext i
    change Fin.snoc (α := fun _ : Fin (m+1) => ℝ) v (-∑ j, v j) i.castSucc = v i
    simp
  right_inv v := by
    apply Subtype.ext
    apply PiLp.ext
    intro i
    let w := fun j : Fin m => (v : AnglesEuclidean (m+1)) j.castSucc
    change Fin.snoc (α := fun _ : Fin (m+1) => ℝ) w (-∑ j, w j) i = (v : AnglesEuclidean (m+1)) i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · have h := v.property
      change (∑ i, (v : AnglesEuclidean (m+1)) i) = 0 at h
      rw [Fin.sum_univ_castSucc] at h
      rw [Fin.snoc_last]
      dsimp only [w]
      linarith
    · simp [w]
  map_add' a b := by
    apply Subtype.ext
    apply PiLp.ext
    intro i
    change Fin.snoc (α := fun _ : Fin (m+1) => ℝ) (a+b) (-∑ j, (a+b) j) i = Fin.snoc (α := fun _ : Fin (m+1) => ℝ) a (-∑ j, a j) i + Fin.snoc (α := fun _ : Fin (m+1) => ℝ) b (-∑ j, b j) i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [Finset.sum_add_distrib,add_comm]
  map_smul' c a := by
    apply Subtype.ext
    apply PiLp.ext
    intro i
    change Fin.snoc (α := fun _ : Fin (m+1) => ℝ) (c • a) (-∑ j, (c • a) j) i = c * Fin.snoc (α := fun _ : Fin (m+1) => ℝ) a (-∑ j, a j) i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [← Finset.mul_sum]

def realTangentEquiv (m : ℕ) : (Fin m → ℝ) ≃L[ℝ] tangentPlane (m+1) :=
  (realTangentLinearEquiv m).toContinuousLinearEquiv

theorem tangentPlane_finrank (m : ℕ) : Module.finrank ℝ (tangentPlane (m+1)) = m := by
  rw [← (realTangentLinearEquiv m).finrank_eq]
  simp

def physicalPlaneMeasure (m : ℕ) [MeasurableSpace (tangentPlane (m+1))]
    [BorelSpace (tangentPlane (m+1))] : Measure (tangentPlane (m+1)) :=
  Measure.map (realTangentEquiv m) volume

theorem physicalPlaneMeasure_haar (m : ℕ) [MeasurableSpace (tangentPlane (m+1))]
    [BorelSpace (tangentPlane (m+1))] : (physicalPlaneMeasure m).IsAddHaarMeasure :=
  (realTangentEquiv m).isAddHaarMeasure_map _

theorem independent_to_plane_integral (m : ℕ) [MeasurableSpace (tangentPlane (m+1))]
    [BorelSpace (tangentPlane (m+1))] (f : tangentPlane (m+1) → ℝ) :
    (∫ y : Fin m → ℝ, f (realTangentMap y)) = ∫ v, f v ∂physicalPlaneMeasure m := by
  exact ((realTangentEquiv m).toHomeomorph.measurableEmbedding.integral_map f).symm

def planeVandermonde {n : ℕ} (y : tangentPlane n) : ℝ :=
  ∏ j : Fin n, ∏ i : Fin j.val,
    (((y : AnglesEuclidean n) ⟨i.val, i.isLt.trans j.isLt⟩) - (y : AnglesEuclidean n) j)^2

theorem planeVandermonde_smul {n : ℕ} (r : ℝ) (y : tangentPlane n) :
    planeVandermonde (r • y) = r^(2*pairCount n) * planeVandermonde y := by
  have he (i j : Fin n) : (((r • y : tangentPlane n) : AnglesEuclidean n) i -
      ((r • y : tangentPlane n) : AnglesEuclidean n) j)^2 =
      r^2 * (((y : AnglesEuclidean n) i) - ((y : AnglesEuclidean n) j))^2 := by
    change (r*(y : AnglesEuclidean n) i-r*(y : AnglesEuclidean n) j)^2 =
      r^2*((y : AnglesEuclidean n) i-(y : AnglesEuclidean n) j)^2
    ring
  unfold planeVandermonde
  simp_rw [he,Finset.prod_mul_distrib]
  simp [Finset.prod_pow_eq_pow_sum, sum_finite_ranks, pow_mul]

/-- Haar polar integration for the actual squared Vandermonde, multiplied by
an arbitrary radial profile (indicators of annuli and model poles included).
The dimensional factor and the factor of Vandermonde are both accounted for. -/
theorem polar_vandermonde_integral {m : ℕ} (hm : 0 < m) [MeasurableSpace (tangentPlane (m+1))]
    [BorelSpace (tangentPlane (m+1))] (μ : Measure (tangentPlane (m+1))) [μ.IsAddHaarMeasure] (f : ℝ → ℝ) :
    (∫ y, planeVandermonde y * f ‖y‖ ∂μ) =
      (∫ ω, angularVandermonde (m+1) ω ∂μ.toSphere) *
        ∫ r in Ioi (0 : ℝ), r^(m-1+2*pairCount (m+1))*f r := by
  let E := tangentPlane (m+1)
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by rwa [tangentPlane_finrank])
  let A : Metric.sphere (0 : E) 1 → ℝ := angularVandermonde (m+1)
  let G : Ioi (0 : ℝ) → ℝ := fun r => (r : ℝ)^(2*pairCount (m+1))*f r
  let H := fun s : Metric.sphere (0 : E) 1 × Ioi (0 : ℝ) => A s.1 * G s.2
  let e := homeomorphUnitSphereProd E
  have hpolar (x : ({0}ᶜ : Set E)) : planeVandermonde x.1 * f ‖x.1‖ = H (e x) := by
    let s := e x
    have hvec : x.1 = (s.2 : ℝ) • s.1.1 := by
      have hinv := congrArg Subtype.val (e.symm_apply_apply x)
      exact hinv.symm
    have hnorm : ‖x.1‖ = (s.2 : ℝ) := by simp [s,e]
    change _ = A s.1 * G s.2
    rw [hnorm,hvec,planeVandermonde_smul]
    change (s.2 : ℝ)^(2*pairCount (m+1)) * A s.1 * f s.2 = A s.1 * ((s.2 : ℝ)^(2*pairCount (m+1))*f s.2)
    ring
  have hr : (∫ r : Ioi (0 : ℝ), G r ∂Measure.volumeIoiPow (m-1)) =
      ∫ r in Ioi (0 : ℝ), r^(m-1+2*pairCount (m+1))*f r := by
    simp only [Measure.volumeIoiPow, ENNReal.ofReal]
    rw [integral_withDensity_eq_integral_smul]
    · rw [integral_subtype_comap measurableSet_Ioi (fun a : ℝ => Real.toNNReal (a^(m-1)) • (a^(2*pairCount (m+1))*f a))]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro r hpos
      dsimp only
      rw [NNReal.smul_def,Real.coe_toNNReal _ (pow_nonneg hpos.out.le _),smul_eq_mul,pow_add]
      ring
    · exact (measurable_subtype_coe.pow_const _).real_toNNReal
  calc
    _ = ∫ x : ({0}ᶜ : Set E), planeVandermonde x.1*f ‖x.1‖ ∂(μ.comap (↑)) := by
      rw [integral_subtype_comap (measurableSet_singleton _).compl (fun v : E => planeVandermonde v*f ‖v‖),
        restrict_compl_singleton]
    _ = ∫ x : ({0}ᶜ : Set E), H (e x) ∂(μ.comap (↑)) := by simp_rw [hpolar]
    _ = ∫ s, H s ∂μ.toSphere.prod (Measure.volumeIoiPow (Module.finrank ℝ E - 1)) :=
      μ.measurePreserving_homeomorphUnitSphereProd.integral_comp (Homeomorph.measurableEmbedding _) H
    _ = _ := by
      rw [tangentPlane_finrank, integral_prod_mul,hr]

theorem physical_polar_formula {m : ℕ} (hm : 0 < m) :
    ∃ A : ℝ, 0 < A ∧ ∀ f : ℝ → ℝ,
      (∫ y : Fin m → ℝ, planeVandermonde (realTangentMap y)*f ‖realTangentMap y‖) =
        A * ∫ r in Ioi (0 : ℝ), r^((m+1)*(m+1)-2)*f r := by
  let : MeasurableSpace (tangentPlane (m+1)) := borel _
  have : BorelSpace (tangentPlane (m+1)) := ⟨rfl⟩
  let μ := physicalPlaneMeasure m
  have : μ.IsAddHaarMeasure := physicalPlaneMeasure_haar m
  refine ⟨∫ ω, angularVandermonde (m+1) ω ∂μ.toSphere, angular_mass_pos (by omega) μ, ?_⟩
  intro f
  rw [independent_to_plane_integral m (fun v => planeVandermonde v*f ‖v‖)]
  have he : m-1+2*pairCount (m+1) = (m+1)*(m+1)-2 := by
    have h := twice_pairCount_add (m+1)
    omega
  simpa only [he] using polar_vandermonde_integral hm μ f

def criticalProfile (n : ℕ) (δ t r : ℝ) : ℝ :=
  (Ioc (Real.sqrt t) δ).indicator (fun a => a ^ (-(2*((criticalOrder n : ℤ)+1)))) r

def independentCriticalAnnulus (m : ℕ) (δ t : ℝ) : ℝ :=
  ∫ y : Fin m → ℝ, planeVandermonde (realTangentMap y) * criticalProfile (m+1) δ t ‖realTangentMap y‖

theorem critical_profile_radial {n : ℕ} (hn : 2 ≤ n) {δ t : ℝ} (ht : 0 < t) (hr : Real.sqrt t ≤ δ) :
    (∫ r in Ioi (0 : ℝ), r^(n*n-2)*criticalProfile n δ t r) = criticalAnnulus n δ t := by
  have hpos := Real.sqrt_pos.mpr ht
  have he (r : ℝ) (hr' : 0 < r) : r^(n*n-2) * r^(-(2*((criticalOrder n : ℤ)+1))) =
      r ^ (radialExponent n (criticalOrder n+1)) := by
    rw [← zpow_natCast, ← zpow_add₀ hr'.ne']
    congr 1
    unfold radialExponent
    have hnn : 2 ≤ n*n := by nlinarith
    omega
  have hfn : (fun r : ℝ => r^(n*n-2)*criticalProfile n δ t r) =
      (Ioc (Real.sqrt t) δ).indicator (fun r => r^(radialExponent n (criticalOrder n+1))) := by
    funext r
    by_cases h : r ∈ Ioc (Real.sqrt t) δ
    · simp only [criticalProfile, indicator_of_mem h]
      exact he r (hpos.trans h.1)
    · simp [criticalProfile,h]
  have hsub : Ioc (Real.sqrt t) δ ⊆ Ioi (0 : ℝ) := fun _ hu => hpos.trans hu.1
  rw [hfn,setIntegral_indicator measurableSet_Ioc,inter_eq_right.mpr hsub,
    criticalAnnulus,intervalIntegral.integral_of_le hr]

/-- This is an actual integral in the original independent angular coordinates
with their own Lebesgue volume, not a separately posited radial constant. -/
theorem independent_critical_period_diverges {m : ℕ} (hm : 0 < m) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (independentCriticalAnnulus m δ) (𝓝[>] 0) atTop := by
  obtain ⟨A,hA,hpolar⟩ := physical_polar_formula hm
  have hl := (criticalAnnulus_diverges (n := m+1) (by omega) hδ).const_mul_atTop hA
  have hs : ∀ᶠ t in 𝓝[>] (0:ℝ), Real.sqrt t < δ :=
    (show Tendsto Real.sqrt (𝓝[>] (0 : ℝ)) (𝓝 0) from
      by simpa using (Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds).eventually_lt_const hδ
  apply hl.congr'
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0:ℝ)), hs] with t ht hsmall
  exact ((hpolar (criticalProfile (m+1) δ t)).trans (congrArg (A*·) (critical_profile_radial (by omega) ht hsmall.le))).symm

end
end LinIsing.ISO
