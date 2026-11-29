import IsingCommon.ISOObservableJets

/-! The original selected ray in the upper E-plane suffices for every
physical observable and the lower-order polynomial R on that ray. -/
namespace LinIsing.ISO
noncomputable section
open Set Filter Complex Metric MvPolynomial
open scoped Topology BigOperators

theorem physical_observable_resonance {p : Phase} (o : Observable) {J x : ℝ} (hJ : 0<J) (hx : admittedGridEnergy p .plus x)
    {n : ℕ} (hn : leastResonantOrder p .plus x n) :
    ∃ ε>0,jetGrowth (susceptibilityGerm p J o) (fun t => collarCoordinate p o (ray x ε t)) (criticalOrder n) := by
  obtain ⟨ε,he,hk,hl⟩ := physical_first_resonance p .plus x hx n hn
  obtain ⟨h₀,h₂⟩ := admitted_energy_interval hx
  have hF : jetGrowth (fullEnergy p .plus) (ray x ε) (criticalOrder n) := ⟨hk,hl⟩
  refine ⟨ε,he,?_⟩
  let z := upperTemperatureChart p (x:ℂ)
  let γ := fun t => temperatureChart p (ray x ε t)
  obtain ⟨_,hz,_,_⟩ := upper_temperature_chart_germ p h₀ h₂
  obtain ⟨ha,hd⟩ := energy_derivative_nonzero hz
  have hU := tilted_ray_upper (x:=x) he
  have hγ : Tendsto γ (𝓝[>] (0:ℝ)) (𝓝 z) := (temperature_chart_upper_limit p h₀ h₂).comp hU
  have hr := hU.eventually (upper_positive_region h₀)
  have hright : (fun t => energy (γ t))=ᶠ[𝓝[>] (0:ℝ)] ray x ε := hr.mono (fun _ h => (physical_temperature_chart (positive_region_slit h).1 p).2.2.1)
  have hf : ∀ᶠ t in 𝓝[>] (0:ℝ),AnalyticAt ℂ (fullEnergy p .plus) (energy (γ t)) := by
    filter_upwards [hr,hright] with t ht hu; rw [hu]; exact fullEnergy_analytic p .plus _ (positive_region_slit ht).1
  have htemp (field : Bool) : jetGrowth (temperatureObservable p J field) γ (criticalOrder n) := by
    obtain ⟨hb,hb₀⟩ := multiplier_unit p hJ field hz
    have h := unit_pullback_growth hb ha hb₀ hd hγ hf (jetGrowth_congr_path hright.symm hF)
    apply jetGrowth_congr_germs _ h
    exact hr.mono (fun _ ht => (observable_multiplier_eq p J field (physical_temperature_chart (positive_region_slit ht).1 p).2.2.2).symm)
  cases o with
  | particles => exact hF
  | reduced => exact htemp false
  | physical => exact htemp true

theorem polynomial_ray_bound {ι : Type*} (P : MvPolynomial ι ℂ) {v : ι → ℝ → ℂ}
    (h : ∀ i,∃ B : ℝ,∀ᶠ t in 𝓝[>] (0:ℝ),‖v i t‖≤B) :
    ∃ B : ℝ,∀ᶠ t in 𝓝[>] (0:ℝ),‖eval (fun i => v i t) P‖≤B := by
  induction P using MvPolynomial.induction_on with
  | C a => exact ⟨‖a‖,Eventually.of_forall (fun _ => by simp)⟩
  | add P Q hP hQ =>
    obtain ⟨A,hA⟩ := hP; obtain ⟨B,hB⟩ := hQ; refine ⟨A+B,?_⟩
    filter_upwards [hA,hB] with t ht hu; rw [map_add]; exact (norm_add_le _ _).trans (add_le_add ht hu)
  | mul_X P j hP =>
    obtain ⟨A,hA⟩ := hP; obtain ⟨B,hB⟩ := h j; refine ⟨max 0 A*B,?_⟩
    filter_upwards [hA,hB] with t ht hu
    rw [map_mul,eval_X,norm_mul]
    exact mul_le_mul (ht.trans (le_max_right _ _)) hu (norm_nonneg _) (le_max_left _ _)

theorem original_coordinate_ray_limit (p : Phase) (o : Observable) {x ε : ℝ} (hx : 0<x) (h₂ : x<2) (he : 0<ε) :
    ∃ z : ℂ,Tendsto (fun t => collarCoordinate p o (ray x ε t)) (𝓝[>] (0:ℝ)) (𝓝 z) := by
  cases o with
  | particles => exact ⟨(x:ℂ),(tilted_ray_upper he).mono_right nhdsWithin_le_nhds⟩
  | reduced | physical => exact ⟨_,(temperature_chart_upper_limit p hx h₂).comp (tilted_ray_upper he)⟩

theorem lower_polynomial_same_ray {Y : ℂ → ℂ} {γ : ℝ → ℂ} {z : ℂ} {k : ℕ} (hk : 0<k) (ht : Tendsto γ (𝓝[>] (0:ℝ)) (𝓝 z))
    (g : jetGrowth Y γ k) (R : MvPolynomial (Fin ((k-1)+2)) ℂ) :
    ∃ B : ℝ,∀ᶠ t in 𝓝[>] (0:ℝ),‖eval (jetArguments (k-1) Y (γ t)) R‖≤B := by
  apply polynomial_ray_bound R (v:=fun i t => jetArguments (k-1) Y (γ t) i)
  intro i
  induction i using Fin.cases with
  | zero => exact ⟨‖z‖+1,(ht.norm.eventually_lt_const (by linarith : ‖z‖<‖z‖+1)).mono (fun _ hh => hh.le)⟩
  | succ j => exact g.2 j.val (by have hj := j.isLt; omega)

end
end LinIsing.ISO
