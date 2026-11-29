import IsingCommon.UISDCLocalModeMoments

/-! True derivative of the complete dispersion divided by its actual
center value. Its analytic logarithm costs O(Q/n), with a common radius
independent of particle number. -/
namespace LinIsing.UISDC.Negative
noncomputable section
open Set Filter Complex Metric
open scoped Topology BigOperators

def windingDerivative {s n : ℕ} (F : Family s) (η : Fin s→ℂ) (t : ℂ) (v : Fin n→ℂ) : ℂ :=
  deriv (fun z => edgeGamma (phase F) (fun z => F.chart z η) z (fun i => windingCenter n+v i)) t

def derivativeRatio {s n : ℕ} (F : Family s) (η : Fin s→ℂ) (t : ℂ) (v : Fin n→ℂ) : ℂ :=
  windingDerivative F η t v/windingDerivative F η (tau n:ℂ) (0:Fin n→ℂ)

theorem physical_derivative_log {s : ℕ} {F : Family s} (hF : Admissible F) {η : Fin s→ℂ}
    (hη : η∈parameterSet F) {L : ℝ} (hL : 0<L) :
    ∃ σ>0, ∃ C>0,∀ᶠ n : ℕ in atTop,∀ v : Fin n→ℂ,∀ t : ℂ,
      (∑ i,v i)=0 → displacementSquare n v<σ → ‖t-(tau n:ℂ)‖≤L*displacementSquare n v/(n:ℝ) →
      windingDerivative F η (tau n:ℂ) (0:Fin n→ℂ)≠0 ∧ windingDerivative F η t v≠0 ∧
      exp (log (derivativeRatio F η t v))=derivativeRatio F η t v ∧
      ‖log (derivativeRatio F η t v)‖≤C*displacementSquare n v/(n:ℝ) := by
  let g := physicalScalar F η
  have ha := (physical_scalar_origin hF hη).1
  obtain ⟨r,K,hr,hK,h⟩ := exists_phase_derivative_ratio_bound ha (physical_origin_slope_ne hF hη)
  obtain ⟨s,hs,hA⟩ := Metric.eventually_nhds_iff.mp ha.eventually_analyticAt
  obtain ⟨r',M,hr',hM,_,hlog⟩ := analytic_scalar_lipschitz_ball (analyticAt_clog one_mem_slitPlane)
  obtain ⟨S,hS,_,hbox⟩ := pole_chart_neighborhood (lt_min hr hs) hL
  let D := K*(L+1)
  have hD : 0<D := by dsimp [D];positivity
  let σ := min S (min r' 1 / D)
  refine ⟨σ,lt_min hS (div_pos (lt_min hr' zero_lt_one) hD),M*D,mul_pos hM hD,?_⟩
  filter_upwards [hbox,eventually_ge_atTop (1:ℕ)] with n hh hn
  intro v t hsum hv hu
  let τ : ℂ := tau n
  let d := windingCenter n
  let Q := displacementSquare n v
  have hnr : 1≤(n:ℝ) := by exact_mod_cast hn
  let R := min r s
  have hsubs : ball ((0:ℂ),(0:ℂ)) R⊆ball (0,0) s := ball_subset_ball (min_le_right _ _)
  have hsubr : ball ((0:ℂ),(0:ℂ)) R⊆ball (0,0) r := ball_subset_ball (min_le_left _ _)
  obtain ⟨hc,ht,hi,_⟩ := hh v t (hv.trans_le (min_le_left _ _)) hu
  obtain ⟨hcen,hest⟩ := h n hn τ d t v hsum (hsubr hc) (hsubr ht) (fun i => hsubr (hi i))
  have ha' : DifferentiableAt ℂ g (τ,d) := (hA (mem_ball.mp (hsubs hc))).differentiableAt
  have hzero (i : Fin n) : DifferentiableAt ℂ g (τ,d+(0:Fin n→ℂ) i) := by simpa using ha'
  have hcen' : windingDerivative F η τ (0:Fin n→ℂ)=(n:ℂ)*phaseTemperatureDerivative g (τ,d) := by
    change deriv (fun z => ∑ i,g (z,d+(0:Fin n→ℂ) i)) τ=_
    rw [(phaseTemperatureSum_hasDerivAt n g d τ 0 hzero).deriv]
    simp [phaseTemperatureSum,phaseTemperatureDerivative]
  have hcir : windingDerivative F η t v=phaseTemperatureSum n g d t v :=
    (phaseTemperatureSum_hasDerivAt n g d t v (fun i => (hA (mem_ball.mp (hsubs (hi i)))).differentiableAt)).deriv
  have hden : windingDerivative F η τ (0:Fin n→ℂ)≠0 := by
    rw [hcen']
    exact mul_ne_zero (by exact_mod_cast (Nat.ne_of_gt hn)) hcen
  let a := derivativeRatio F η t v
  have hrange : ‖a-1‖≤D*Q/(n:ℝ) := by
    change ‖windingDerivative F η t v/windingDerivative F η τ (0:Fin n→ℂ)-1‖≤_
    rw [hcir,hcen']
    apply hest.trans
    calc K*(‖t-τ‖+Q/(n:ℝ)) ≤ K*(L*Q/(n:ℝ)+Q/(n:ℝ)) := by gcongr
         _=D*Q/(n:ℝ) := by dsimp [D];ring
  have hsmall : D*Q<min r' 1 := by
    have hh := (lt_div_iff₀ hD).mp (hv.trans_le (min_le_right _ _))
    linarith
  have habs := hrange.trans (div_le_self (mul_nonneg hD.le (displacementSquare_nonneg n v)) hnr)
  have hne : a≠0 := by
    intro hz
    have ht' := habs.trans_lt (hsmall.trans_le (min_le_right _ _))
    rw [hz,zero_sub,norm_neg,norm_one] at ht'
    exact (lt_irrefl _ ht')
  have hnum : windingDerivative F η t v≠0 := fun hz => hne (by change windingDerivative F η t v/_=0;rw [hz,zero_div])
  have hmem : a∈ball (1:ℂ) r' := by rw [mem_ball,dist_eq_norm];exact habs.trans_lt (hsmall.trans_le (min_le_left _ _))
  have hl := hlog 1 (mem_ball_self hr') a hmem
  rw [Complex.log_one,sub_zero] at hl
  refine ⟨hden,hnum,exp_log hne,?_⟩
  exact hl.trans ((mul_le_mul_of_nonneg_left hrange hM.le).trans_eq (by ring))

end
end LinIsing.UISDC.Negative
