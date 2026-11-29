import IsingCommon.UISDCLocalParticleJets
import IsingCommon.UISDCLocalCoefficientInterchange

/-! Interchange every fixed coefficient with the original independent-angle
integral. The derivative identity on a smaller disk is obtained by dominated
differentiation; iterating it never assumes regularity of an integrated jet. -/
namespace LinIsing.UISDC.Negative
noncomputable section
open Set Filter Complex Metric MeasureTheory BoundaryJets.Tails
open scoped Topology BigOperators

theorem physical_particle_angular_coefficients {s : ℕ} {F : Family s} (hF : Admissible F)
    {η : Fin s→ℂ} (hη : η∈parameterSet F) (d : ℕ) (ho : Odd (d+1)) (j : ℕ) :
    let μ := volume.restrict (fundamentalCube d)
    let f := fun x : Fin d→ℝ => iteratedDeriv j (fun t=>oddTorusDensity F η t x) 0/(j.factorial:ℂ)
    Integrable f μ ∧ iteratedDeriv j (oddTorusTerm F η d) 0/(j.factorial:ℂ)=∫ x,f x∂μ := by
  obtain ⟨e,he,a,ha,A,_,κ,_,L,_,hhh⟩ := odd_torus_kernel_disk hF (K:={η}) isCompact_singleton (singleton_subset_iff.mpr hη)
  let n := d+1
  let r := a*(0+1/(n:ℝ)^2)
  have hr : 0<r := by dsimp [r,n];positivity
  have h (x : Fin d→ℝ) (z : ℂ) (hz : z∈closedBall 0 r) :
      AnalyticAt ℂ (fun t=>oddTorusDensity F η t x) z ∧ ‖oddTorusDensity F η z x‖≤L*(n:ℝ)*(A^n*Real.exp (-κ*(n:ℝ)^2)) := by
    simpa only [Complex.ofReal_zero,neg_zero] using hhh η (mem_singleton _) d ho x 0 ⟨le_rfl,he.le⟩ z (by simpa only [Complex.ofReal_zero,neg_zero] using hz)
  let μ := volume.restrict (fundamentalCube d)
  let : IsFiniteMeasure μ := fundamentalCube_finite d
  obtain ⟨hi,he⟩ := integral_all_coefficients (μ:=μ) j hr (fun z _=>(physical_torus_measurable F η z d).aestronglyMeasurable)
    (fun x z hz=>(h x z hz).1) (fun x z hz=>(h x z hz).2)
  dsimp only
  refine ⟨hi.div_const _,?_⟩
  change iteratedDeriv j (fun t=>∫ x,oddTorusDensity F η t x∂μ) 0/(j.factorial:ℂ)=_
  rw [he,integral_div]

end
end LinIsing.UISDC.Negative
