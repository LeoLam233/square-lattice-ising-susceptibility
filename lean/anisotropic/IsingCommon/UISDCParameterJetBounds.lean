import IsingCommon.UISDCAuxiliaryJets
namespace LinIsing.UISDC.Noncollinear
noncomputable section
open Set Metric Filter Complex
open scoped Topology
def mixedDirections {d : ℕ} (j : ℕ) (I : List (Fin d)) : List (ParameterPoint d) :=
  List.replicate j (1,0) ++ I.map parameterDirection

theorem mixed_jet_eq {d : ℕ} {f : ParameterPoint d→ℂ} {p : ParameterPoint d}
    (hf : AnalyticAt ℂ f p) (I : List (Fin d)) (j : ℕ) :
    directionalJets (mixedDirections j I) f p=Collar.mixedDerivative I j (fun z η=>f (z,η)) p.1 p.2 := by
  induction j generalizing p with
  | zero => simpa only [mixedDirections,List.replicate_zero,List.nil_append,Collar.mixedDerivative,iteratedDeriv_zero]
              using parameter_jet_eq hf I
  | succ j ih =>
    let g := directionalJets (mixedDirections j I) f
    let u := fun z : ℂ=>(z,p.2)
    have hu : HasDerivAt u (1,(0 : Fin d→ℂ)) p.1 := (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
    have hnear : ∀ᶠ z in 𝓝 p.1,AnalyticAt ℂ f (u z) := hu.continuousAt.eventually hf.eventually_analyticAt
    have he : (g ∘ u) =ᶠ[𝓝 p.1] (fun z=>Collar.mixedDerivative I j (fun v η=>f (v,η)) z p.2) :=
      hnear.mono fun _ hz=>ih hz
    have hh := ((jets_analytic hf (mixedDirections j I)).differentiableAt.hasFDerivAt.comp_hasDerivAt p.1 hu).deriv
    simp only [mixedDirections,List.replicate_succ,List.cons_append,directionalJets,Collar.mixedDerivative,iteratedDeriv_succ]
    exact hh.symm.trans he.deriv_eq

theorem mixed_cauchy_bound {d : ℕ} (f : ParameterPoint d→ℂ) (I : List (Fin d)) (j : ℕ)
    {p : ParameterPoint d} {r M : ℝ} (hr : 0<r) (hf : AnalyticOnNhd ℂ f (closedBall p r))
    (hb : ∀ y∈closedBall p r,‖f y‖≤M) :
    ‖Collar.mixedDerivative I j (fun z η=>f (z,η)) p.1 p.2‖≤cauchyCost (mixedDirections j I).length r*M := by
  rw [←mixed_jet_eq (hf _ (mem_closedBall_self hr.le)) I j]
  apply directional_cauchy _ _ hr hf hb
  intro v hv
  rcases List.mem_append.mp hv with h|h
  · obtain rfl := List.eq_of_mem_replicate h
    simp [Prod.norm_def]
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    exact parameter_direction_norm i

end
end LinIsing.UISDC.Noncollinear
