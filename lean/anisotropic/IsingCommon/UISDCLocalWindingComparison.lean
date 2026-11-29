import IsingCommon.UISDCLocalCentralBetaError
import IsingCommon.UISDCLocalWindingIntegrability

/-! Integral comparison on the original real winding, split at
x=32 n²/j. The true residue is integrated over the physical winding
ball and the complex beta kernel over the whole zero-sum plane. -/
namespace LinIsing.UISDC.Negative
noncomputable section
open Set Filter Complex MeasureTheory
open IsingBulk.AnisoF002.NegativeHT.Angular
open scoped Topology BigOperators

theorem central_shapes_inside {s : ℕ} {F : Family s} (hF : Admissible F) {σ : ℝ} (hσ : 0<σ) :
    ∀ᶠ d : ℕ in atTop,∀ η∈parameterSet F,∀ v : constrainedPlane d,∀ δ : ℝ,0≤δ → δ≤1 →
      shapeX (modelH F η (d+1)).re v≤32*δ^2 → v∈windingRegion d σ := by
  have hs : Tendsto (fun d : ℕ => d+1) atTop atTop := tendsto_add_atTop_nat 1
  obtain ⟨m,hm⟩ := exists_nat_gt (65*Real.pi^2/σ)
  filter_upwards [hs.eventually (physical_radial_size hF),hs.eventually (eventually_ge_atTop m)] with d hsize hd
  intro η hη v δ hδ hsmall hx
  let n := d+1
  let N : ℝ := n
  let x := shapeX (modelH F η n).re v
  have hn : 0<N := by dsimp [N,n];positivity
  have ht := hm.trans_le (show (m:ℝ)≤N by dsimp only [N,n];exact_mod_cast hd)
  have ht' := (div_lt_iff₀ hσ).mp ht
  have hh := (hsize η hη (‖v‖^2) (sq_nonneg _)).2
  change ‖v‖^2≤2*Real.pi^2*x/N at hh
  change ‖v‖^2<σ-Real.pi^2/N
  have hδ₂ : δ^2≤1 := by simpa using pow_le_pow_left₀ hδ hsmall 2
  have hx' : x≤32 := by change x≤32*δ^2 at hx;linarith only [hx,hδ₂]
  have hq := (le_div_iff₀ hn).mp hh
  have hq' := hq.trans (mul_le_mul_of_nonneg_left hx' (by positivity))
  rw [lt_sub_iff_add_lt]
  apply (mul_lt_mul_iff_left₀ hn).mp
  have hv' : (‖v‖^2+Real.pi^2/N)*N= ‖v‖^2*N+Real.pi^2 := by field_simp
  rw [hv']
  linarith only [hq',ht']

theorem winding_region_measurable (d : ℕ) (σ : ℝ) : MeasurableSet (windingRegion d σ) :=
  (isOpen_lt (by fun_prop) continuous_const).measurableSet

theorem integral_central_tail_error {d : ℕ} (hd : 0<d) (j : ℕ) (hj : alpha (d+1)<(j:ℝ)+1)
    {h ρ : ℂ} (ha : 0<h.re) {σ c u b : ℝ} (hu : 0<u) (hb : 0≤b) (P : constrainedPlane d→ℂ)
    (hP : IntegrableOn P (windingRegion d σ) (independentMeasure d))
    (hcent : ∀ v : constrainedPlane d,v≠0 → v∉shapeTail d h.re c →
      v∈windingRegion d σ ∧ ‖P v-ρ*physicalBetaKernel d j h v‖≤‖ρ‖*(betaRealKernel d j h.re v*Fourth.angularLift (angularError u) v))
    (htail : ∀ v∈windingRegion d σ,v∈shapeTail d h.re c → ‖P v‖≤‖ρ‖*b*betaRealKernel d j (h.re/2) v) :
    ‖(∫ v in windingRegion d σ,P v ∂independentMeasure d)-ρ*physicalBetaPeriod d j h‖ ≤
      ‖ρ‖*((physicalBetaPeriod d j (h.re:ℂ)).re*(∫ θ : AngularSphere d,angularError u θ ∂angularLaw d)+
        (b+1)*(∫ v in shapeTail d h.re c,betaRealKernel d j (h.re/2) v ∂independentMeasure d)) := by
  let U := windingRegion d σ
  let V := shapeTail d h.re c
  let ν := independentMeasure d
  let f := fun v : constrainedPlane d => U.indicator P v-ρ*physicalBetaKernel d j h v
  let A := fun v : constrainedPlane d => betaRealKernel d j h.re v*Fourth.angularLift (angularError u) v
  let B := V.indicator (betaRealKernel d j (h.re/2))
  have hU : MeasurableSet U := winding_region_measurable _ _
  have hV : MeasurableSet V := measurable_shape_tail _ _ _
  have hAi : Integrable A ν := beta_angular_error_integrable hd j hj ha hu
  have hBi : Integrable B ν := (beta_real_kernel_integrable hd j hj (half_pos ha)).indicator hV
  have hf : Integrable f ν := (hP.integrable_indicator hU).sub ((physical_beta_kernel_integrable hd j hj ha).const_mul ρ)
  have hE : (∫ v,f v ∂ν)=(∫ v in U,P v ∂ν)-ρ*physicalBetaPeriod d j h := by
    unfold f
    rw [integral_sub (hP.integrable_indicator hU) ((physical_beta_kernel_integrable hd j hj ha).const_mul ρ),integral_indicator hU,integral_const_mul]
    rfl
  have hAi₀ (v : constrainedPlane d) : 0≤A v := by
    apply mul_nonneg (beta_real_kernel_nonneg j ha v)
    unfold Fourth.angularLift
    split_ifs with h
    · exact le_rfl
    · exact sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hu.le (add_nonneg zero_le_one (Fourth.W_nonneg _))))
  have he (v : constrainedPlane d) (hv : v≠0) : ‖f v‖≤‖ρ‖*(A v+(b+1)*B v) := by
    by_cases hvV : v∈V
    · have hhalf : 0≤betaRealKernel d j (h.re/2) v := beta_real_kernel_nonneg j (half_pos ha) _
      have hp : ‖U.indicator P v‖≤‖ρ‖*b*betaRealKernel d j (h.re/2) v := by
        by_cases hloc : v∈U
        · rw [indicator_of_mem hloc];exact htail v hloc hvV
        · rw [indicator_of_notMem hloc,norm_zero];positivity
      have hm := beta_complex_le_doubled j ha v
      calc ‖f v‖≤‖U.indicator P v‖+‖ρ*physicalBetaKernel d j _ v‖ := norm_sub_le _ _
           _≤‖ρ‖*b*betaRealKernel d j (Complex.re h/2) v+‖ρ‖*betaRealKernel d j (Complex.re h/2) v := by
             rw [norm_mul];exact add_le_add hp (mul_le_mul_of_nonneg_left hm (norm_nonneg _))
           _≤_ := by
             change _≤‖ρ‖*(A v+(b+1)*V.indicator _ v)
             rw [indicator_of_mem hvV]
             nlinarith only [mul_nonneg (norm_nonneg ρ) (hAi₀ v)]
    · obtain ⟨hvU,hh⟩ := hcent v hv hvV
      change ‖U.indicator P v-ρ*physicalBetaKernel d j _ v‖≤‖ρ‖*(A v+(b+1)*V.indicator _ v)
      rw [indicator_of_mem hvU,indicator_of_notMem hvV,mul_zero,add_zero]
      exact hh
  obtain ⟨v,hv,_⟩ := exists_planeVandermonde_pos hd
  let : Nontrivial (constrainedPlane d) := ⟨⟨v,0,hv⟩⟩
  have hz : ν ({0}:Set (constrainedPlane d))=0 := measure_singleton _
  have hbound := (norm_integral_le_integral_norm f).trans (integral_mono_ae hf.norm ((hAi.add (hBi.const_mul (b+1))).const_mul ‖ρ‖)
    ((measure_eq_zero_iff_ae_notMem.mp hz).mono (fun v hv => he v hv)))
  rw [hE,integral_const_mul] at hbound
  change ‖(∫ v in U,P v ∂ν)-ρ*physicalBetaPeriod d j h‖≤‖ρ‖*(∫ v,A v+(b+1)*B v ∂ν) at hbound
  rw [integral_add hAi (hBi.const_mul (b+1)),integral_const_mul] at hbound
  have hi : (∫ x,A x ∂ν)=(physicalBetaPeriod d j (h.re:ℂ)).re*(∫ θ : AngularSphere d,angularError u θ ∂angularLaw d) :=
    positive_angular_mass hd j hj ha _
  rw [hi,show (∫ x,B x ∂ν)=∫ x in V,betaRealKernel d j (h.re/2) x ∂ν from integral_indicator hV] at hbound
  exact hbound

end
end LinIsing.UISDC.Negative
