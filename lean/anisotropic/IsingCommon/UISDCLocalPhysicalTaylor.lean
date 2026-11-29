import IsingCommon.UISDCLocalAngularTaylor
import IsingCommon.UISDCLocalSharpAlgebra

/-! The unaveraged third/fourth-order estimate at the first winding,
using the actual t-slope and actual complex h_n of the original integrand. -/
namespace LinIsing.UISDC.Negative
noncomputable section
open Set Filter Complex Metric
open scoped Topology BigOperators

def normalSlope {s : ℕ} (F : Family s) (η : Fin s→ℂ) (n : ℕ) : ℂ :=
  -I*F.chart (tau n:ℂ) η/(Real.sin (phase F):ℂ)

def saddlePosition {s n : ℕ} (F : Family s) (η : Fin s→ℂ) (v : Fin n→ℂ) : ℂ :=
  (tau n:ℂ)+modelH F η n*(∑ i,v i^2)/(2*(n:ℂ))

theorem physical_taylor_center_jets {s : ℕ} {F : Family s} (hF : Admissible F) {η : Fin s→ℂ} (hη : η∈parameterSet F) :
    ∀ᶠ n : ℕ in atTop,
      phaseTemperatureDerivative (physicalScalar F η) ((tau n:ℂ),windingCenter n)=normalSlope F η n ∧
      angularJet 2 (physicalScalar F η) ((tau n:ℂ),windingCenter n)= -(normalSlope F η n)*modelH F η n := by
  let g := physicalScalar F η
  have hcent := IsingBulk.Anisotropic.NegativeDominance.tau_complex_tendsto_zero.prodMk_nhds
    IsingBulk.Anisotropic.NegativeDominance.winding_angle_complex_tendsto_zero
  have hA := hcent.eventually (physical_scalar_origin hF hη).1.eventually_analyticAt
  filter_upwards [hA,physical_center_jets hF] with n hn hj
  let t : ℂ := tau n
  let q := windingCenter n
  have ha : AnalyticAt ℂ g (t,q) := hn
  have hlin := ha.differentiableAt.hasFDerivAt.comp_hasDerivAt (f:=fun z : ℂ => (z,q)) t
    ((hasDerivAt_id' t).prodMk (hasDerivAt_const t q))
  have h₁ : HasDerivAt (fun z : ℂ => g (z,q)) (normalSlope F η n) t := (hj η hη).2.1
  constructor
  · exact hlin.unique h₁
  · have h₂ := (hj η hη).2.2.2.deriv
    change iteratedDeriv 2 (fun z : ℂ => g (t,z)) q=_
    simp only [iteratedDeriv_succ,iteratedDeriv_zero]
    calc deriv (deriv (fun z : ℂ => g (t,z))) q =
           I*F.chart t η*modelH F η n/(Real.sin (phase F):ℂ) := h₂
         _=_ := by unfold normalSlope;dsimp only [t];ring

theorem normal_slope_lower {s : ℕ} {F : Family s} (hF : Admissible F) {η : Fin s→ℂ} (hη : η∈parameterSet F) :
    ∃ c>0,∀ᶠ n : ℕ in atTop,c≤‖normalSlope F η n‖ := by
  let a := -I*F.chart 0 η/(Real.sin (phase F):ℂ)
  have ha : a≠0 := fun hz => physical_origin_slope_ne hF hη ((physical_scalar_origin hF hη).2.trans hz)
  have hb := (chart_continuousAt_zero hF hη).tendsto.comp IsingBulk.Anisotropic.NegativeDominance.tau_complex_tendsto_zero
  have ht : Tendsto (normalSlope F η) atTop (𝓝 a) := (tendsto_const_nhds.mul hb).div_const _
  have hpos := norm_pos_iff.mpr ha
  exact ⟨‖a‖/2,half_pos hpos,(ht.norm.eventually (Ioi_mem_nhds (half_lt_self hpos))).mono (fun _ h => h.le)⟩

theorem physical_weighted_taylor {s : ℕ} {F : Family s} (hF : Admissible F) {η : Fin s→ℂ} (hη : η∈parameterSet F) :
    ∃ R>0, ∃ M>0,∀ᶠ n : ℕ in atTop,∀ t : ℂ,∀ v : Fin n→ℂ,
      (∑ i,v i)=0 → ((tau n:ℂ),windingCenter n)∈ball ((0:ℂ),(0:ℂ)) R →
      (t,windingCenter n)∈ball ((0:ℂ),(0:ℂ)) R →
      (∀ i,(t,windingCenter n+v i)∈ball ((0:ℂ),(0:ℂ)) R) →
      edgeGamma (phase F) (fun z => F.chart z η) t (fun i => windingCenter n+v i)=(n:ℂ)*((phase F:ℂ)*I) →
      (n:ℝ)*‖normalSlope F η n‖*‖t-saddlePosition F η v‖≤
        M*((n:ℝ)*‖t-(tau n:ℂ)‖^2+‖t-(tau n:ℂ)‖*displacementSquare n v+
          (Real.pi/(n:ℝ))*(∑ i,‖v i‖^3)+∑ i,‖v i‖^4) := by
  let g := physicalScalar F η
  have heven (t q : ℂ) : g (t,-q)=g (t,q) := edge_dispersion_even _ _ _ _
  obtain ⟨R,M,hR,hM,hB⟩ := exists_uniform_full_phase_expansion (physical_scalar_origin hF hη).1 heven
  refine ⟨R,hR,M,hM,?_⟩
  filter_upwards [physical_taylor_center_jets hF hη,eventually_ge_atTop (1:ℕ)] with n hj hn
  intro t v hsum hc ht hv heq
  let τ : ℂ := tau n
  let d := windingCenter n
  have h := hB n τ d t v hsum hc ht hv
  have hroot : (∑ i,g (t,d+v i))=(n:ℂ)*((phase F:ℂ)*I) := heq
  have hcenter : g (τ,d)=(phase F:ℂ)*I := physical_scalar_center hF η n
  have nq : ‖d‖=Real.pi/(n:ℝ) := by dsimp [d,windingCenter];rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  change ‖(∑ i,g (t,d+v i))-(n:ℂ)*g (τ,d)-(n:ℂ)*phaseTemperatureDerivative g (τ,d)*(t-τ)-
    (angularJet 2 g (τ,d)/2)*(∑ i,v i^2)‖≤_ at h
  rw [hroot,hcenter,sub_self,zero_sub,←neg_mul,←neg_mul,hj.1,hj.2,normalized_phase_residual hn,nq] at h
  have e : t-saddlePosition F η v=t-τ-modelH F η n*(∑ i,v i^2)/(2*(n:ℂ)) := by dsimp [saddlePosition,τ];ring
  rwa [e]

end
end LinIsing.UISDC.Negative
