import IsingCommon.UISDCFrechetCircle
import IsingCommon.UISDCParameterJetBounds

/-! Iterated Cauchy estimates under the manuscript's original
Frechet-holomorphy hypothesis, also on the larger auxiliary polydisk. -/
noncomputable section
namespace LinIsing.UISDC.Noncollinear
open Set Metric Filter Complex
open scoped Topology
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [FiniteDimensional ℂ X]

theorem jets_holomorphic {f : X→ℂ} {U : Set X} (hU : IsOpen U) (hf : DifferentiableOn ℂ f U)
    (I : List X) (hI : ∀ v∈I,‖v‖≤1) : DifferentiableOn ℂ (directionalJets I f) U := by
  induction I with
  | nil => exact hf
  | cons v I ih => exact holomorphic_partial hU (ih fun w hw=>hI w (List.mem_cons_of_mem _ hw)) (hI v List.mem_cons_self)

theorem directional_cauchy_holomorphic {f : X→ℂ} {U : Set X} (hU : IsOpen U)
    (hf : DifferentiableOn ℂ f U) (I : List X) (hI : ∀ v∈I,‖v‖≤1)
    {p : X} {r M : ℝ} (hr : 0<r) (hsub : closedBall p r⊆U) (hb : ∀ x∈closedBall p r,‖f x‖≤M) :
    ‖directionalJets I f p‖≤cauchyCost I.length r*M := by
  induction I generalizing p r with
  | nil => simpa [directionalJets,cauchyCost] using hb p (mem_closedBall_self hr.le)
  | cons v I ih =>
    let g := directionalJets I f
    have hv := hI v List.mem_cons_self
    have hw : ∀ w∈I,‖w‖≤1 := fun w hh=>hI w (List.mem_cons_of_mem _ hh)
    have hG := jets_holomorphic hU hf I hw
    have hsmall : closedBall p (r/2)⊆closedBall p r := closedBall_subset_closedBall (by linarith)
    have hg (x) (hx : x∈closedBall p (r/2)) : ‖g x‖≤cauchyCost I.length (r/2)*M := by
      have hh : closedBall x (r/2)⊆closedBall p r := closedBall_subset_closedBall' (by linarith only [mem_closedBall.mp hx])
      exact ih hw (half_pos hr) (hh.trans hsub) (fun y hy=>hb y (hh hy))
    have hd := norm_fderiv_cauchy (half_pos hr) (fun x hx=>hG.differentiableAt (hU.mem_nhds (hsub (hsmall hx)))) hg
    calc
      ‖fderiv ℂ g p v‖≤‖fderiv ℂ g p‖*‖v‖ := (fderiv ℂ g p).le_opNorm v
      _≤‖fderiv ℂ g p‖ := by simpa using mul_le_mul_of_nonneg_left hv (norm_nonneg (fderiv ℂ g p))
      _≤cauchyCost I.length (r/2)*M/(r/2) := hd
      _=cauchyCost (v::I).length r*M := by simp only [List.length_cons,cauchyCost];ring

theorem parameter_list_norm {d : ℕ} (I : List (Fin d)) : ∀ v∈I.map parameterDirection,‖v‖≤1 := by
  intro v hv
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hv
  exact parameter_direction_norm i

theorem mixed_direction_norm {d : ℕ} (j : ℕ) (I : List (Fin d)) : ∀ v∈mixedDirections j I,‖v‖≤1 := by
  intro v hv
  rcases List.mem_append.mp hv with h|h
  · obtain rfl := List.eq_of_mem_replicate h
    simp [Prod.norm_def]
  · exact parameter_list_norm I _ h

theorem parameter_jet_holomorphic {d : ℕ} {f : ParameterPoint d→ℂ} {U : Set (ParameterPoint d)}
    (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) {p : ParameterPoint d} (hp : p∈U) (I : List (Fin d)) :
    directionalJets (I.map parameterDirection) f p=Collar.parameterDerivative I (fun η=>f (p.1,η)) p.2 := by
  induction I generalizing p with
  | nil => rfl
  | cons i I ih =>
    let g := directionalJets (I.map parameterDirection) f
    let u := fun z : ℂ=>(p.1,Function.update p.2 i z)
    have hu : HasDerivAt u (parameterDirection i) (p.2 i) :=
      (hasDerivAt_const (p.2 i) p.1).prodMk (hasDerivAt_update p.2 i (p.2 i))
    have he : u (p.2 i)=p := by simp [u]
    have hn : ∀ᶠ z in 𝓝 (p.2 i),u z∈U := hu.continuousAt.preimage_mem_nhds (he.symm ▸ hU.mem_nhds hp)
    have hh : (g ∘ u) =ᶠ[𝓝 (p.2 i)] (fun z=>Collar.parameterDerivative I (fun η=>f (p.1,η)) (Function.update p.2 i z)) :=
      hn.mono (fun _ hz=>ih hz)
    have hd := (((jets_holomorphic hU hf _ (parameter_list_norm I)).differentiableAt (hU.mem_nhds hp)).hasFDerivAt.comp_hasDerivAt_of_eq (p.2 i) hu he.symm).deriv
    exact hd.symm.trans hh.deriv_eq

theorem mixed_jet_holomorphic {d : ℕ} {f : ParameterPoint d→ℂ} {U : Set (ParameterPoint d)}
    (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) {p : ParameterPoint d} (hp : p∈U) (I : List (Fin d)) (j : ℕ) :
    directionalJets (mixedDirections j I) f p=Collar.mixedDerivative I j (fun z η=>f (z,η)) p.1 p.2 := by
  induction j generalizing p with
  | zero => simpa only [mixedDirections,List.replicate_zero,List.nil_append,Collar.mixedDerivative,iteratedDeriv_zero] using parameter_jet_holomorphic hU hf hp I
  | succ j ih =>
    let g := directionalJets (mixedDirections j I) f
    let u := fun z : ℂ=>(z,p.2)
    have hu : HasDerivAt u (1,(0 : Fin d→ℂ)) p.1 := (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
    have hn : ∀ᶠ z in 𝓝 p.1,u z∈U := hu.continuousAt.preimage_mem_nhds (hU.mem_nhds hp)
    have he : (g ∘ u) =ᶠ[𝓝 p.1] (fun z=>Collar.mixedDerivative I j (fun v η=>f (v,η)) z p.2) := hn.mono fun _ hz=>ih hz
    have hd := (((jets_holomorphic hU hf _ (mixed_direction_norm j I)).differentiableAt (hU.mem_nhds hp)).hasFDerivAt.comp_hasDerivAt p.1 hu).deriv
    simp only [mixedDirections,List.replicate_succ,List.cons_append,directionalJets,Collar.mixedDerivative,iteratedDeriv_succ]
    exact hd.symm.trans he.deriv_eq

theorem mixed_cauchy_holomorphic {d : ℕ} {f : ParameterPoint d→ℂ} {U : Set (ParameterPoint d)}
    (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) (I : List (Fin d)) (j : ℕ)
    {p : ParameterPoint d} {r M : ℝ} (hr : 0<r) (hsub : closedBall p r⊆U) (hb : ∀ y∈closedBall p r,‖f y‖≤M) :
    ‖Collar.mixedDerivative I j (fun z η=>f (z,η)) p.1 p.2‖≤cauchyCost (mixedDirections j I).length r*M := by
  rw [←mixed_jet_holomorphic hU hf (hsub (mem_closedBall_self hr.le)) I j]
  exact directional_cauchy_holomorphic hU hf _ (mixed_direction_norm j I) hr hsub hb

end LinIsing.UISDC.Noncollinear
