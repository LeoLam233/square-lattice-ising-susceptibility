import IsingCommon.UISDCLocalDensityContinuity
import IsingCommon.UISDCLocalRealDensityComparison
import IsingCommon.UISDCLocalHessianCost

/-! The actual (not totalized) integral of each first winding exists on
the original ball of independent coordinates, for every Taylor order.
The estimates apply to the same selected analytic pole as in the
pointwise comparison. -/
namespace LinIsing.UISDC.Negative
noncomputable section
open Set Filter Complex Metric MeasureTheory
open IsingBulk.AnisoF002.NegativeHT.Angular
open scoped Topology BigOperators

theorem shift_from_sharp_bound {s d : ℕ} (F : Family s) (η : Fin s→ℂ) (v : constrainedPlane d)
    {C H : ℝ} (hC : 0≤C) (hH : ‖modelH F η (d+1)‖≤H) {t : ℂ} (hv : ‖v‖^2<1)
    (he : ‖t-saddlePosition F η (complexify v:Fin (d+1)→ℂ)‖≤C/((d+1:ℕ):ℝ)*shapeRemainder (complexify v:Fin (d+1)→ℂ)) :
    ‖t-(tau (d+1):ℂ)‖≤(3*C+H)*displacementSquare (d+1) (complexify v)/((d+1:ℕ):ℝ) := by
  let n := d+1
  let N : ℝ := n
  let Q := ‖v‖^2
  let τ : ℂ := tau n
  let t₀ := saddlePosition F η (complexify v:Fin n→ℂ)
  have hN : 1≤N := by dsimp [N,n];exact_mod_cast Nat.succ_pos d
  have hn : 0<N := zero_lt_one.trans_le hN
  have hQ : 0≤Q := sq_nonneg _
  have hH₀ := (norm_nonneg _).trans hH
  have hQeq := (complexify_square v).2
  have hrem := shape_remainder_reduction (Nat.succ_pos d) (complexify v:Fin n→ℂ) (hQeq ▸ hv) (by norm_num : (1:ℝ)≤1)
  rw [hQeq] at hrem ⊢
  have hR : ‖t-t₀‖≤3*C*Q/N := by
    have hi : N⁻¹≤1 := inv_le_one_of_one_le₀ hN
    change shapeRemainder _≤Q*(N⁻¹+2*1) at hrem
    have hh := hrem.trans (mul_le_mul_of_nonneg_left (by linarith only [hi] : N⁻¹+2*1≤3) hQ)
    exact (he.trans (mul_le_mul_of_nonneg_left hh (div_nonneg hC hn.le))).trans_eq (by ring)
  have hT : ‖t₀-τ‖≤H*Q/N := by
    change ‖(tau n:ℂ)+modelH F η n*(∑ i,((complexify v:Fin n→ℂ) i)^2)/(2*(n:ℂ))-(tau n:ℂ)‖≤_
    rw [add_sub_cancel_left,(complexify_square v).1,norm_div,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),Complex.norm_two,Complex.norm_natCast]
    have hh : ‖modelH F η n‖*Q≤H*Q := mul_le_mul_of_nonneg_right hH hQ
    exact div_le_div₀ (mul_nonneg hH₀ hQ) hh hn (by change N≤2*N;linarith)
  have htri : ‖t-τ‖≤‖t-t₀‖+‖t₀-τ‖ := by simpa only [dist_eq_norm] using dist_triangle t t₀ τ
  exact htri.trans ((add_le_add hR hT).trans_eq (by ring))

theorem selected_winding_regular {s : ℕ} {F : Family s} (hF : Admissible F) {η : Fin s→ℂ}
    (hη : η∈parameterSet F) {C : ℝ} (hC : 0<C) :
    ∃ R>0,∀ᶠ d : ℕ in atTop, Odd (d+1) → ∀ S : ℝ,∀ T : complexPlane (d+1)→ℂ,
      AnalyticOnNhd ℂ T (shapeBall (d+1) S) →
      (∀ v : constrainedPlane d,‖v‖^2<S →
        let w := complexify v
        let t := T w
        windingField F η (w:Fin (d+1)→ℂ) t=0 ∧ 0<t.re ∧
        ‖t-saddlePosition F η (w:Fin (d+1)→ℂ)‖≤C/((d+1:ℕ):ℝ)*shapeRemainder (w:Fin (d+1)→ℂ)) →
      ∀ v : constrainedPlane d,‖v‖^2<min R S → ∀ j : ℕ,ContinuousAt (windingDensity F η j (windingCenter (d+1)) T) v := by
  obtain ⟨K,hK,hcurv⟩ := hessian_close_uniform hF
  let L := 3*C+(K+1)
  have hL : 0<L := by dsimp [L];positivity
  let l := fun t : ℂ => chosenLog F.logSheet (F.chart t η)
  have hA : AnalyticAt ℂ l 0 := ((admissible_chart_analytic hF hη).clog (admissible_chart_slit hF hη)).add analyticAt_const
  obtain ⟨r,hr,hl⟩ := Metric.eventually_nhds_iff.mp hA.eventually_analyticAt
  obtain ⟨r',hr',hg⟩ := Metric.eventually_nhds_iff.mp (physical_scalar_origin hF hη).1.eventually_analyticAt
  obtain ⟨S₁,hS₁,hs₁,hbox⟩ := pole_chart_neighborhood (lt_min hr hr') hL
  obtain ⟨S₂,hS₂,_,_,hdens⟩ := physical_residue_log_at_root hF hη hL
  refine ⟨min S₁ S₂,lt_min hS₁ hS₂,?_⟩
  have hs : Tendsto (fun d : ℕ => d+1) atTop atTop := tendsto_add_atTop_nat 1
  filter_upwards [hs.eventually hcurv,hs.eventually hbox,hs.eventually hdens] with d hcurv hbox hdens
  intro ho S T hT hdata v hv j
  let n := d+1
  let w := complexify v
  let t := T w
  let B := fun z : ℂ => F.chart z η
  let q := shapeAngles (d:=d) (windingCenter n)
  obtain ⟨hvR,hvS⟩ := lt_min_iff.mp hv
  obtain ⟨hv₁,hv₂⟩ := lt_min_iff.mp hvR
  have hQ : displacementSquare n w=‖v‖^2 := (complexify_square v).2
  have hQ₁ : displacementSquare n w<S₁ := hQ.trans_lt hv₁
  have hQ₂ : displacementSquare n w<S₂ := hQ.trans_lt hv₂
  obtain ⟨hz,htpos,hsharp⟩ := hdata v hvS
  have hn : 1≤(n:ℝ) := by exact_mod_cast Nat.succ_pos d
  have hK' := (hcurv η hη).1.trans (div_le_self hK.le (by nlinarith only [hn,sq_nonneg ((n:ℝ)-1)] : 1≤(n:ℝ)^2))
  have htri := dist_triangle (modelH F η n) 1 0
  simp only [dist_eq_norm,sub_zero,norm_one] at htri
  have hH : ‖modelH F η n‖≤K+1 := htri.trans (add_le_add hK' (le_refl 1))
  have hu := shift_from_sharp_bound F η v hC.le hH (hv₁.trans_le hs₁) hsharp
  obtain ⟨_,hb,hp,_⟩ := hbox w t hQ₁ hu
  obtain ⟨hD,hquot,_,_⟩ := hdens ho w t w.property hQ₂ hu hz
  have hnz := mul_ne_zero (residue_constant_ne_zero hF η (Nat.succ_pos d)) (exp_ne_zero (residueLog F η t (w:Fin n→ℂ)))
  have hW : edgeDividedWeight (phase F) B (l t) t (q v)≠0 := by
    intro hz'
    apply hnz
    rw [←hquot]
    change (-2)*edgeDividedWeight (phase F) B (l t) t (q v)/_=0
    rw [hz',mul_zero,zero_div]
  have hw : w∈shapeBall n S := hQ.trans_lt hvS
  have ht := (hT w hw).continuousAt.comp (complexify_continuous d).continuousAt
  have hlog := (hl ((le_max_left _ _).trans_lt ((show max (dist t 0) (dist (windingCenter n) 0)<min r r' from mem_ball.mp hb).trans_le (min_le_left _ _)))).continuousAt
  have hgi (i : Fin n) : AnalyticAt ℂ (fun p : ℂ × ℂ => edgeDispersion (phase F) B p.1 p.2) (t,q v i) :=
    hg ((mem_ball.mp (hp i)).trans_le (min_le_right _ _))
  have ht₀ : t≠0 := by
    intro hzero
    exact htpos.ne' (by change t.re=0;rw [hzero];rfl)
  exact raw_oriented_density_continuousAt (t:=fun v => T (complexify v)) (q:=q) (phase F) B l ht hlog
    (fun i => (winding_coords_continuous _ i).continuousAt) hgi hW hD ht₀

theorem winding_integrable_on_smaller {s d : ℕ} (F : Family s) (η : Fin s→ℂ) (j : ℕ) (T : complexPlane (d+1)→ℂ)
    {σ S : ℝ} (hσ : 0<σ) (hsmall : σ<S)
    (hc : ∀ v : constrainedPlane d,‖v‖^2<S → ContinuousAt (windingDensity F η j (windingCenter (d+1)) T) v) :
    let p := windingDensity F η j (windingCenter (d+1)) T
    let m := windingDensity F η j (-windingCenter (d+1)) (fun w => T (-w))
    (IntegrableOn p (windingRegion d σ) (independentMeasure d) ∧ IntegrableOn m (windingRegion d σ) (independentMeasure d)) ∧
    (∫ v in windingRegion d σ,m v ∂independentMeasure d)=(∫ v in windingRegion d σ,p v ∂independentMeasure d) := by
  let p := windingDensity F η j (windingCenter (d+1)) T
  let K := closedBall (0:constrainedPlane d) (Real.sqrt σ)
  have hsc := Real.sq_sqrt hσ.le
  have hK : ContinuousOn p K := by
    intro v hv
    have hle : ‖v‖≤Real.sqrt σ := by simpa only [K,mem_closedBall,dist_zero_right] using hv
    exact (hc v ((pow_le_pow_left₀ (norm_nonneg _) hle 2).trans_lt (hsc.trans_lt hsmall))).continuousWithinAt
  have hKi : IntegrableOn p K (independentMeasure d) := hK.integrableOn_compact (isCompact_closedBall _ _)
  have hsub : windingRegion d σ ⊆ K := by
    intro v hv
    change ‖v‖^2<σ-Real.pi^2/((d+1:ℕ):ℝ) at hv
    have h0 : 0≤Real.pi^2/((d+1:ℕ):ℝ) := by positivity
    have hle : ‖v‖^2≤(Real.sqrt σ)^2 := by rw [hsc];linarith only [h0,hv]
    exact mem_closedBall_zero_iff.mpr ((sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp hle)
  have hi := hKi.mono_set hsub
  obtain ⟨href,he⟩ := first_two_winding_integrals F η j T σ
  exact ⟨⟨hi,href.mpr hi⟩,he⟩

end
end LinIsing.UISDC.Negative
