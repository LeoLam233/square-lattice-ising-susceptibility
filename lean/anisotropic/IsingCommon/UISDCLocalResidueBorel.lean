import IsingCommon.UISDCLocalSelectedKernel
import IsingCommon.UISDCLocalOddTorusMeasure

/-! The pole Taylor density is Borel on the constrained real torus, also
at coincident labels. All numerator and derivative factors use the same
physical branch and the very same continuous moving pole. -/
namespace LinIsing.UISDC.Negative
noncomputable section
open Set Filter Complex Metric MeasureTheory BoundaryJets.Tails IsingBulk.AnisoF002.Isotropic
open scoped Topology BigOperators

theorem physical_displacements_measurable (d : ℕ) : Measurable (physicalShortDisplacements (d:=d)) := by
  apply Measurable.of_eval
  intro i
  exact transferShortAngle_measurable.comp ((constrained_coordinate_continuous d i).measurable.sub measurable_const)

theorem oriented_density_local_box {s : ℕ} {F : Family s} (hF : Admissible F) {η : Fin s→ℂ} (hη : η∈parameterSet F) :
    ∃ e>0,∀ n : ℕ,∀ q : Fin n→ℝ,∀ t : ℂ,‖t‖<e → (∀ i,|q i|<e) →
    let B := fun w=>F.chart w η
    let l := fun w=>chosenLog F.logSheet (B w)
    let Q := fun i=>(q i:ℂ)
    ContinuousAt l t ∧ (∀ i,AnalyticAt ℂ (physicalScalar F η) (t,Q i)) ∧
      edgeDividedWeight (phase F) B (l t) t Q≠0 := by
  let φ := phase F
  let g := physicalScalar F η
  let l := fun t : ℂ=>chosenLog F.logSheet (F.chart t η)
  let z₀ := (φ:ℂ)*I
  have hsz : sinh z₀≠0 := by
    change sinh ((φ:ℂ)*I)≠0
    rw [sinh_mul_I,←ofReal_sin]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (admissible_sine_pos hF).ne') I_ne_zero
  have hll : AnalyticAt ℂ l 0 := ((admissible_chart_analytic hF hη).clog (admissible_chart_slit hF hη)).add analyticAt_const
  obtain ⟨r,hr,hg⟩ := Metric.mem_nhds_iff.mp (physical_scalar_origin hF hη).1.eventually_analyticAt
  obtain ⟨r₁,hr₁,hl⟩ := Metric.mem_nhds_iff.mp hll.eventually_analyticAt
  obtain ⟨r₂,hr₂,hpair⟩ := Metric.mem_nhds_iff.mp ((Complex.continuous_sinh.continuousAt (x:=z₀)).eventually_ne hsz)
  obtain ⟨r₃,hr₃,hsine⟩ := Metric.mem_nhds_iff.mp ((sineHalfDiv_analytic 0 trivial).continuousAt.eventually_ne (sineHalfDiv_zero ▸ (by norm_num : (1/2:ℂ)≠0)))
  have hgc : g (0,0)=z₀ := by
    change physicalScalar F η (0,0)=_
    have hev := rough_spectral_value F η 0 0
    simp only [angleLoss,Real.cos_zero,sub_self,ofReal_zero] at hev
    exact hev.symm.trans (rough_scalar_diagonal hF η 0)
  obtain ⟨r₄,hr₄,hclose⟩ := Metric.mem_nhds_iff.mp (((physical_scalar_origin hF hη).1.continuousAt).tendsto.eventually (ball_mem_nhds (g (0,0)) hr₂))
  let e := min (min r r₁) (min (r₃/2) r₄)
  have he : 0<e := lt_min (lt_min hr hr₁) (lt_min (half_pos hr₃) hr₄)
  refine ⟨e,he,?_⟩
  intro n q t ht hq
  let Q := fun i=>(q i:ℂ)
  have hty := ht.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hqn (i) : ‖Q i‖<e := by simpa only [Q,Complex.norm_real,Real.norm_eq_abs] using hq i
  have hbox {b : ℝ} (heb : e≤b) (i) : (t,Q i)∈ball ((0:ℂ),(0:ℂ)) b := by
    rw [mem_ball,Prod.dist_eq,max_lt_iff,dist_zero_right,dist_zero_right]
    exact ⟨ht.trans_le heb,(hqn i).trans_le heb⟩
  have hgi (i) : AnalyticAt ℂ g (t,Q i) := hg (hbox ((min_le_left _ _).trans (min_le_left _ _)) i)
  have hgnear (i) : g (t,Q i)∈ball z₀ r₂ := hgc ▸ hclose (hbox ((min_le_right _ _).trans (min_le_right _ _)) i)
  have hhalf (i k) : (g (t,Q i)+g (t,Q k))/2∈ball z₀ r₂ := by
    rw [mem_ball,dist_eq_norm,show (g (t,Q i)+g (t,Q k))/2-z₀=((g (t,Q i)-z₀)+(g (t,Q k)-z₀))/2 by ring,norm_div,Complex.norm_two]
    exact (div_lt_iff₀ (by norm_num)).mpr ((norm_add_le _ _).trans_lt (by linarith only [mem_ball_iff_norm.mp (hgnear i),mem_ball_iff_norm.mp (hgnear k)]))
  have hsin (i k) : sineHalfDiv (Q i-Q k)≠0 := by
    apply hsine
    rw [mem_ball,dist_zero_right]
    have hrad : e≤r₃/2 := (min_le_right _ _).trans (min_le_left _ _)
    exact (norm_sub_le _ _).trans_lt (by linarith only [hqn i,hqn k,hrad])
  have hnorm : particleNormalization n (l t)≠0 := div_ne_zero (exp_ne_zero _) (mul_ne_zero (by exact_mod_cast n.factorial_ne_zero) (pow_ne_zero _ (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))))
  refine ⟨(hl (mem_ball_zero_iff.mpr hty)).continuousAt,hgi,?_⟩
  unfold edgeDividedWeight
  apply mul_ne_zero (mul_ne_zero hnorm (Finset.prod_ne_zero_iff.mpr (fun i _=>inv_ne_zero (hpair (hgnear i)))))
  exact Finset.prod_ne_zero_iff.mpr (fun p _=>div_ne_zero (pow_ne_zero 2 (hsin p.1 p.2)) (pow_ne_zero 2 (hpair (hhalf p.1 p.2))))

def poleTaylorDensity {s n : ℕ} (F : Family s) (η : Fin s→ℂ) (r : ℝ) (j : ℕ) (q : Fin n→ℝ) :=
  orientedDensity (phase F) (fun z=>F.chart z η) (fun z=>chosenLog F.logSheet (F.chart z η)) (fun i=>(q i:ℂ)) (selectedPole F η r q) j

theorem torus_pole_measurable {s n : ℕ} (F : Family s) (η : Fin s→ℂ) (r σ : ℝ) (j : ℕ)
    (hC : ContinuousOn (poleTaylorDensity F η r j) (smallConfigurations n σ)) :
    Measurable ((smallConfigurations n σ).indicator (poleTaylorDensity F η r j)) := by
  classical
  exact hC.measurable_piecewise continuousOn_const (smallConfigurations_open _ _).measurableSet

end
end LinIsing.UISDC.Negative
