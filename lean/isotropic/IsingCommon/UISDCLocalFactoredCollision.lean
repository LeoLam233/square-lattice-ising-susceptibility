import IsingCommon.UISDCLocalImplicitCollision
import IsingCommon.UISDCLocalAnalyticDivision

/-! First paragraph of the proof of A.4: an actual analytic unit and
the analytic zero graph with quadratic part on the constrained plane. -/
namespace LinIsing.UISDC.LocalPeriod
noncomputable section
open Set Filter
open scoped Topology

theorem factored_denominator {dim : ℕ} {D : AngularCoordinates dim × ℂ→ℂ} {d h : ℂ}
    (hol : AnalyticAt ℂ D 0) (hd : d≠0) (hexp : expansion D d h) :
    ∃ (pole : AngularCoordinates dim→ℂ) (U : AngularCoordinates dim × ℂ→ℂ),
      AnalyticAt ℂ pole 0 ∧ pole 0=0 ∧ (∀ᶠ v in 𝓝 0,D (v,pole v)=0) ∧
      (∃ J>(0:ℝ), ∀ᶠ v in 𝓝 0, ‖pole v+(h/d)*quadratic v‖≤J*‖v‖^3) ∧
      AnalyticAt ℂ U 0 ∧ U 0=d ∧ (∀ᶠ y in 𝓝 0, U y≠0) ∧
      ∀ᶠ y in 𝓝 0, D y=U y*(y.2-pole y.1) := by
  obtain ⟨pole,hp,hp0,hroot,hquad⟩ := implicit_quadratic_pole hol hd hexp
  obtain ⟨U,hU,hU0,hfactor⟩ := AnalyticDivision.factor_along_root hol hp hp0 hroot (expansion_axis hexp).2
  exact ⟨pole,U,hp,hp0,hroot,hquad,hU,hU0,hU.continuousAt.eventually_ne (hU0 ▸ hd),hfactor⟩

end
end LinIsing.UISDC.LocalPeriod
