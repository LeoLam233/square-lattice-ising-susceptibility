import IsingCommon.UISDCProfiles
import IsingCommon.UISDCNormalSeries

/-! Restriction of the actual full susceptibility to each physical
temperature line, including the physical energy-field prefactor. -/
noncomputable section
namespace LinIsing.UISDC.Lines
open Set Complex Targets

theorem slice_analytic (r : ℝ) (t : ℂ) : AnalyticAt ℂ (slice r) t :=
  analyticAt_id.div_const.prod ((analyticAt_const.mul analyticAt_id).div_const)

theorem slice_interior {r : ℝ} (hr : 0<r) (phase : Phase) :
    slice r ⁻¹' phaseDomain phase=sliceRegion phase r ∧
    DifferentiableOn ℂ (lineSusceptibility phase r) (sliceRegion phase r) ∧
    ∀ Jx : ℝ,0<Jx → DifferentiableOn ℂ (energySusceptibility phase r Jx) (sliceRegion phase r) := by
  have hreg := Profiles.exact_pullbacks hr phase
  have hmap : MapsTo (slice r) (sliceRegion phase r) (phaseDomain phase) := by
    rw [←hreg]
    exact fun _ h=>h
  have hslice : Differentiable ℂ (slice r) := fun t=>(slice_analytic r t).differentiableAt
  have hfull := (InteriorSite.susceptibility_differentiable phase).comp hslice.differentiableOn hmap
  refine ⟨hreg,hfull,?_⟩
  intro Jx _
  exact (differentiableOn_id.div_const _).mul hfull
end LinIsing.UISDC.Lines
