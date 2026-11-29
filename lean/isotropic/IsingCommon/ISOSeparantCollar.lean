import IsingCommon.ISOObservableResonance
import IsingCommon.ISOMinimalSeparant

/-! Source 489–514. The original separant has a continuous trace on a
single interval. Every differentiated identity on the collar is obtained
by continuation of the relation on the original temperature germ. -/
namespace LinIsing.ISO
noncomputable section
open Set Filter Complex Metric MvPolynomial
open scoped Topology BigOperators

theorem polynomial_evaluation_limit {ι α : Type*} {L : Filter α} {v : ι → α → ℂ} {w : ι → ℂ}
    (P : MvPolynomial ι ℂ) (hv : ∀ i,Tendsto (v i) L (𝓝 (w i))) :
    Tendsto (fun z => eval (fun i => v i z) P) L (𝓝 (eval w P)) := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa only [eval_C] using (tendsto_const_nhds (x:=a) (f:=L))
  | add P Q hP hQ => simpa only [map_add] using! hP.add hQ
  | mul_X P j hP => simpa only [map_mul,eval_X] using! hP.mul (hv j)

def boundaryCoordinate (p : Phase) : Observable → ℝ → ℂ
  | .particles => fun x => x
  | .reduced | .physical => fun x => upperTemperatureChart p (x:ℂ)

theorem boundary_coordinate_trace (p : Phase) (o : Observable) {x : ℝ} (hx : 0<x) (h₂ : x<2) :
    ContinuousAt (boundaryCoordinate p o) x ∧
      Tendsto (collarCoordinate p o) (𝓝[openUpper] (x:ℂ)) (𝓝 (boundaryCoordinate p o x)) := by
  cases o with
  | particles => exact ⟨continuous_ofReal.continuousAt,tendsto_id.mono_left nhdsWithin_le_nhds⟩
  | reduced | physical => exact ⟨(upper_temperature_chart_germ p hx h₂).1.continuousAt.comp continuous_ofReal.continuousAt,temperature_chart_upper_limit p hx h₂⟩

theorem physical_polynomial_trace (p : Phase) (o : Observable) {J : ℝ} (hJ : 0<J) (r : ℕ) (P : MvPolynomial (Fin (r+2)) ℂ) :
    ∃ a b : ℝ,0<a ∧ a<b ∧ b<2 ∧ ∃ T : ℝ → ℂ,ContinuousOn T (Ioo a b) ∧
      ∀ x∈Ioo a b,Tendsto (fun E => eval (jetArguments r (susceptibilityGerm p J o) (collarCoordinate p o E)) P)
        (𝓝[openUpper] (x:ℂ)) (𝓝 (T x)) := by
  obtain ⟨a,b,ha,hab,hb,H⟩ := physical_observable_traces p hJ r
  have h (i : Fin (r+1)) := H o i.val (Nat.le_of_lt_succ i.isLt)
  choose T hC hL using h
  let V : Fin (r+2) → ℝ → ℂ := Fin.cons (boundaryCoordinate p o) T
  let S := fun x : ℝ => eval (fun i => V i x) P
  have hc (x : ℝ) (hx : x∈Ioo a b) (i : Fin (r+2)) : ContinuousWithinAt (V i) (Ioo a b) x := by
    induction i using Fin.cases with
    | zero => exact (boundary_coordinate_trace p o (ha.trans hx.1) (hx.2.trans hb)).1.continuousWithinAt
    | succ j => exact hC j x hx
  refine ⟨a,b,ha,hab,hb,S,fun x hx => polynomial_evaluation_limit P (fun i => hc x hx i),?_⟩
  intro x hx
  apply polynomial_evaluation_limit P (v:=fun i E => jetArguments r (susceptibilityGerm p J o) (collarCoordinate p o E) i)
  intro i
  induction i using Fin.cases with
  | zero => exact (boundary_coordinate_trace p o (ha.trans hx.1) (hx.2.trans hb)).2
  | succ j => exact hL j x hx

theorem separant_collar_analytic (p : Phase) (o : Observable) (J : ℝ) {r : ℕ} (P : MvPolynomial (Fin (r+2)) ℂ) :
    AnalyticOnNhd ℂ (fun E => separantValue r P (susceptibilityGerm p J o) (collarCoordinate p o E)) positiveEnergyRegion := by
  intro E hE
  obtain ⟨hc,hy⟩ := coordinate_on_region p o J hE
  exact (polynomial_curve_analytic (pderiv (Fin.last (r+1)) P) (jet_arguments_analytic hy)).comp hc

theorem physical_prolongation_collar (p : Phase) (o : Observable) {J x₀ a b : ℝ} (hJ : 0<J)
    (hx₀ : x₀∈realInterval p) (ha : 0<a) (hb : b<2) {r : ℕ} (P : MvPolynomial (Fin (r+2)) ℂ)
    (hP : polynomialHolds (initialCoordinate x₀ o) (susceptibilityGerm p J o) P) :
    prolongationOnCollar p o J a b r P := by
  let Y := susceptibilityGerm p J o
  let z₀ := initialCoordinate x₀ o
  obtain ⟨he,hcoord,_⟩ := original_physical_coordinate hx₀ o
  have hY : AnalyticAt ℂ Y z₀ := by rw [show z₀=collarCoordinate p o (energy (x₀:ℂ)) from hcoord.symm]; exact (coordinate_on_region p o J he).2
  have hg : ∀ᶠ z in 𝓝 z₀,AnalyticAt ℂ Y z ∧ eval (jetArguments r Y z) P=0 := hY.eventually_analyticAt.and hP
  obtain ⟨δ,hδ,hU⟩ := Metric.mem_nhds_iff.mp hg
  intro k hk
  obtain ⟨R,hR⟩ := repeated_separant_identity P isOpen_ball (fun z hz => (hU hz).1) (fun z hz => (hU hz).2) k hk
  let G := fun z => separantValue r P Y z*iteratedDeriv k Y z+eval (jetArguments (k-1) Y z) R
  have hInit : G=ᶠ[𝓝 z₀] fun _ => 0 := Filter.eventually_of_mem (Metric.ball_mem_nhds _ hδ) (fun z hz => hR z hz)
  have hA : AnalyticOnNhd ℂ (fun E => G (collarCoordinate p o E)) positiveEnergyRegion := by
    intro E hE
    obtain ⟨hc,hy⟩ := coordinate_on_region p o J hE
    exact (((polynomial_curve_analytic (pderiv (Fin.last (r+1)) P) (jet_arguments_analytic hy)).mul (analytic_energy_derivative hy k)).add
      (polynomial_curve_analytic R (jet_arguments_analytic hy))).comp hc
  have H := carry_zero_to_collar o hx₀ hA hInit
  refine ⟨R,?_,?_⟩
  · intro x hx
    exact (upper_positive_region (ha.trans hx.1)).mono (fun E hE => H hE)
  · intro x hx hg n hn hk'
    obtain ⟨ε,hε,hg⟩ := physical_observable_resonance o hJ hg hn
    rw [←hk'] at hg
    obtain ⟨z,hz⟩ := original_coordinate_ray_limit p o (ha.trans hx.1) (hx.2.trans hb) hε
    exact ⟨ε,hε,hg.1,hg.2,lower_polynomial_same_ray (by omega : 0<k) hz hg R⟩

end
end LinIsing.ISO
