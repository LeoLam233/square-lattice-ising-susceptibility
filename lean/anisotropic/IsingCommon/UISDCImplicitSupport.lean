import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Complex.Basic

/-! Material from the upstream MIT scalar implicit-function bridge.
The exact adopted declaration and original revision are in state/reuse.tsv. -/
namespace LinIsing.UISDC.ImplicitSupport
open Set Filter Metric
open scoped Topology ContDiff
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

theorem exists_analytic_scalar_root {F : E × ℂ → ℂ} {v : E} {t : ℂ}
    (hF : AnalyticAt ℂ F (v,t)) (hz : F (v,t)=0)
    (hd : deriv (fun s => F (v,s)) t≠0) :
    ∃ g : E → ℂ, AnalyticAt ℂ g v ∧ g v=t ∧ ∀ᶠ w in 𝓝 v, F (w,g w)=0 := by
  have hc : ContDiffAt ℂ ω F (v,t) := hF.contDiffAt
  have hin : HasFDerivAt (fun s : ℂ => (v,s)) (ContinuousLinearMap.inr ℂ E ℂ) t := by
    simpa using ((ContinuousLinearMap.inr ℂ E ℂ).hasFDerivAt (x := t)).const_add (v,0)
  have hcomp := hF.differentiableAt.hasFDerivAt.comp t hin
  have hpart := (hF.fun_comp_of_eq (f := fun s : ℂ => (v,s))
    (analyticAt_const.prod analyticAt_id) rfl).differentiableAt.hasDerivAt
  let c := deriv (fun s => F (v,s)) t
  have he : fderiv ℂ F (v,t) ∘L ContinuousLinearMap.inr ℂ E ℂ=
      (ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 c hd)).toContinuousLinearMap :=
    hcomp.unique (hpart.hasFDerivAt_equiv hd)
  have hi : (fderiv ℂ F (v,t) ∘L ContinuousLinearMap.inr ℂ E ℂ).IsInvertible :=
    ⟨ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 c hd),he.symm⟩
  refine ⟨hc.implicitFunction (by simp) hi,
    (hc.contDiffAt_implicitFunction (by simp) hi).analyticAt,
    hc.implicitFunction_apply_self (by simp) hi,?_⟩
  simpa only [hz] using hc.eventually_apply_implicitFunction (by simp) hi

end LinIsing.UISDC.ImplicitSupport
