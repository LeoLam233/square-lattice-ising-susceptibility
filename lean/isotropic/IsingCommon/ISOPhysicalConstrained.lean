import IsingCommon.ISOStokesLimit
import IsingCommon.ISOOneParticle

/-! The undeformed end of the positive-height constrained homotopy is
the original signed Haar integral, with its exact physical inner root
and factorial. The other end is the original three-piece final cycle. -/
namespace LinIsing.ISO
noncomputable section
open Set Filter Complex Metric MeasureTheory
open scoped Topology BigOperators

theorem smooth_initial_section {m : ℕ} (σ : Sign) (f : (Fin m → ℂ) → ℂ) {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) (a : Fin m → ℝ) :
    spatialVolume f (profileHomotopy σ g) 0 a=f (fun i => (a i:ℂ)) := by
  have hz : profileHomotopy σ g (Fin.cons 0 a)=(fun i => (a i:ℂ)) := by funext i; simp [profileHomotopy]
  have hM : (fun (j i : Fin m) => fderiv ℝ (profileHomotopy σ g) (Fin.cons 0 a) (coordinateBasis j.succ) i)=(1 : Matrix (Fin m) (Fin m) ℂ) := by
    ext j i
    rw [profileHomotopy_fderiv σ hg]
    rcases eq_or_ne i j with h|h
    · subst i; simp [profileTangent,coordinateBasis]
    · simp [profileTangent,coordinateBasis,h.symm]
  rw [spatialVolume_eq_product,hz]
  change _*Matrix.det _=_
  rw [hM,Matrix.det_one,mul_one]

theorem physical_initial_section_ae {m : ℕ} (hm : 0<m) (σ : Sign) {x : ℝ} (hx : 0<x) (h₂ : x<2) (f : (Fin m → ℂ) → ℂ) :
    ∀ᵐ a : Fin m → ℝ,spatialVolume f (profileHomotopy σ (periodicContourProfile x)) 0 a=f (fun i => (a i:ℂ)) := by
  have hsmall : ∀ᶠ δ in 𝓝[>] (0:ℝ),0<δ ∧ δ<(Real.pi-endpointAngle x)/4 :=
    by
      have hu : 0<(Real.pi-endpointAngle x)/4 := by linarith [(endpointAngle_range hx h₂).2]
      have hδ : ∀ᶠ δ in 𝓝[>] (0:ℝ),δ<(Real.pi-endpointAngle x)/4 := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hu)
      filter_upwards [self_mem_nhdsWithin,hδ] with δ hd hπ using ⟨hd,hπ⟩
  filter_upwards [volume_approximation_ae_eventually hm σ x 0 f] with a ha
  obtain ⟨δ,he,hδ,hs⟩ := Filter.Eventually.exists (Filter.Eventually.and ha hsmall)
  rw [←he,smooth_initial_section σ f (smoothPeriodicProfile_smooth hx h₂ hδ hs.le)]

theorem physical_real_section_density {m : ℕ} (σ : Sign) (x : ℝ) {y : ℝ} (hy : 0<y) (a : Fin m → ℝ) :
    sectionBulk σ (energyHeight x y) (fun i => (a i:ℂ))=
      bulkDensity σ (fun i => angleRoot (energyHeight x y) (constrainedAngles σ a i)) (fun i => (constrainedAngles σ a i:ℂ)) := by
  have he : complexSection σ (fun i => (a i:ℂ))=(fun i => (constrainedAngles σ a i:ℂ)) := by
    funext i
    cases i using Fin.lastCases with
    | cast i => simp only [complexSection,constrainedAngles,Fin.snoc_castSucc]
    | last => simp [complexSection,constrainedAngles]
  have hρ (r : ℝ) : transferAt (energyHeight x y,(r:ℂ))=angleRoot (energyHeight x y) r := by
    apply sheetRoot_at_upper
    change 0<((x:ℂ)+(y:ℂ)*I-cos (r:ℂ)).im
    simpa [←Complex.ofReal_cos,Complex.mul_im] using hy
  simp only [sectionBulk,liftedBulkDensity,he,hρ]

def constrainedGraphCoefficient {m : ℕ} (σ : Sign) (x t : ℝ) (E : ℂ) : ℂ :=
  haarFactor (m+1)*∫ a in angularCube m,spatialVolume (sectionBulk σ E) (profileHomotopy σ (periodicContourProfile x)) t a

theorem physical_constrained_graph_integral {m : ℕ} (hm : 0<m) (σ : Sign) {x : ℝ} (hx : 0<x) (h₂ : x<2)
    (hno : ∀ θ,onGrid σ (m+1) θ → x≠1+Real.cos θ) :
    ∃ s>0,∀ y∈Ioc 0 s,∀ t∈Icc 0 s,
      constrainedGraphCoefficient (m:=m) σ x t (energyHeight x y)=particleCoefficient σ (m+1) (energyHeight x y) := by
  obtain ⟨s,hs,h⟩ := original_section_stokes hm σ hx h₂ hno
  refine ⟨s,hs,?_⟩
  intro y hy t ht
  rw [constrainedGraphCoefficient,h y hy t ht,particleCoefficient]
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae (s:=angularCube m) (physical_initial_section_ae hm σ hx h₂ (sectionBulk σ (energyHeight x y)))] with a he
  exact he.trans (physical_real_section_density σ x hy.1 a)

end
end LinIsing.ISO
