import IsingCommon.UISDCDirectionalCauchy
import IsingCommon.UISDCLocalCollarTargets
import Mathlib.Analysis.Calculus.Deriv.Pi
namespace LinIsing.UISDC.Noncollinear
noncomputable section
open Set Metric Filter Complex
open scoped Topology
abbrev ParameterPoint (d : ℕ) := ℂ × (Fin d→ℂ)

def parameterDirection {d : ℕ} (i : Fin d) : ParameterPoint d := (0,Pi.single i 1)

theorem parameter_direction_norm {d : ℕ} (i : Fin d) : ‖parameterDirection i‖≤1 := by
  simp [parameterDirection,Prod.norm_def,Pi.norm_single]

theorem parameter_jet_eq {d : ℕ} {f : ParameterPoint d→ℂ} {p : ParameterPoint d}
    (hf : AnalyticAt ℂ f p) (I : List (Fin d)) :
    directionalJets (I.map parameterDirection) f p=Collar.parameterDerivative I (fun η=>f (p.1,η)) p.2 := by
  induction I generalizing p with
  | nil => rfl
  | cons i I ih =>
    let g := directionalJets (I.map parameterDirection) f
    let u := fun z : ℂ=>(p.1,Function.update p.2 i z)
    have hu : HasDerivAt u (parameterDirection i) (p.2 i) :=
      (hasDerivAt_const (p.2 i) p.1).prodMk (hasDerivAt_update p.2 i (p.2 i))
    have he : u (p.2 i)=p := by simp [u]
    have hnear : ∀ᶠ z in 𝓝 (p.2 i),AnalyticAt ℂ f (u z) :=
      hu.continuousAt.eventually (show ∀ᶠ y in 𝓝 (u (p.2 i)),AnalyticAt ℂ f y by rw [he];exact hf.eventually_analyticAt)
    have hh : (g ∘ u) =ᶠ[𝓝 (p.2 i)] (fun z=>Collar.parameterDerivative I (fun η=>f (p.1,η)) (Function.update p.2 i z)) :=
      hnear.mono (fun _ hz=>ih hz)
    have hd := ((jets_analytic hf (I.map parameterDirection)).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq (p.2 i) hu he.symm).deriv
    exact hd.symm.trans hh.deriv_eq

end
end LinIsing.UISDC.Noncollinear
