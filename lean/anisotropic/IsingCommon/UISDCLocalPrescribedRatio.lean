import IsingCommon.UISDCLocalJetHead
import IsingCommon.UISDCLocalNeutralModel
import IsingCommon.UISDCLocalNonzeroModel

/-! Manuscript 2598–2624. The rounded real saddle is used at every
specified odd multiple. The complex ratio here is the full physical
coefficient, after adding all the other particles, windings and remainder. -/
namespace LinIsing.UISDC.Negative
noncomputable section
open Set Filter BoundaryJets.NegativeEdge
open scoped Topology BigOperators

theorem discarded_relative_to_selected {s : ℕ} {F : Family s} (hF : Admissible F) {η : Fin s→ℂ}
    (hη : η∈parameterSet F) :
    let n := resonantParticle F.denominator
    let J := fun k=>nearestSaddleOrder (centerConstant F η) (n k)
    Tendsto (fun k=>Real.exp (upperLogScale (J k)-(J k:ℝ))/‖model F η (n k) (J k)‖) atTop (𝓝 0) := by
  let n := resonantParticle F.denominator
  let J := fun k=>nearestSaddleOrder (centerConstant F η) (n k)
  let y := fun k=>(J k:ℝ)
  let D := fun k=>‖model F η (n k) (J k)‖
  have hj := (prescribed_order_on_every_odd_multiple F hF η).1
  have hn := (prescribed_other_mass hF hη).1
  have hx := (selected_log_model_attains hF hη).eventually_const_le (by norm_num : (-1/2:ℝ)<0)
  have hy : Tendsto y atTop atTop := tendsto_natCast_atTop_atTop.comp hj
  have H := Real.tendsto_exp_neg_atTop_nhds_zero.comp (hy.atTop_mul_const (by norm_num : (0:ℝ)<1/2))
  apply squeeze_zero' _ _ H
  · exact Eventually.of_forall (fun _=>div_nonneg (Real.exp_nonneg _) (norm_nonneg _))
  filter_upwards [hj.eventually_ge_atTop 1,hn,hx] with k hk hne hlog
  have hJ : 0<y k := by dsimp only [y];exact_mod_cast (show 0<J k from hk)
  have hD : 0<D k := norm_pos_iff.mpr hne
  change -1/2≤(Real.log (D k)-upperLogScale (J k))/y k at hlog
  have hh := (le_div_iff₀ hJ).mp hlog
  change Real.exp (upperLogScale (J k)-y k)/D k≤Real.exp (-(y k*(1/2)))
  conv_lhs => rw [←Real.exp_log hD]
  rw [←Real.exp_sub]
  exact Real.exp_le_exp.mpr (by linarith only [hh])

theorem full_prescribed_coefficient {s : ℕ} {F : Family s} (hF : Admissible F) {η : Fin s→ℂ}
    (hη : η∈parameterSet F) :
    let n := resonantParticle F.denominator
    let J := fun k=>nearestSaddleOrder (centerConstant F η) (n k)
    ∃ θ>0,θ≤1/16 ∧
      (∀ᶠ k in atTop,middle θ (n k) (J k)) ∧
      Tendsto (fun k=>boundaryJet F η (J k)/model F η (n k) (J k)) atTop (𝓝 1) := by
  let n := resonantParticle F.denominator
  let J := fun k=>nearestSaddleOrder (centerConstant F η) (n k)
  let M := fun k=>model F η (n k) (J k)
  let D := fun k=>‖M k‖
  obtain ⟨r,_,K,_,σ,_,θ,hθ,hθ₁,_,dec,head,tail⟩ := physical_full_middle_estimate hF hη
  obtain ⟨hJ,hcen,_⟩ := prescribed_order_on_every_odd_multiple F hF η
  have hc : ∀ᶠ k in atTop,middle θ (n k) (J k) := by
    filter_upwards [hJ.eventually_ge_atTop 1,hcen] with k hk h
    exact middle_thinner_cutoff hθ hθ₁ hk h.2.2.2
  refine ⟨θ,hθ,hθ₁,hc,Metric.tendsto_nhds.mpr ?_⟩
  intro ε hε
  let e := ε/4
  have he : 0<e := by dsimp only [e];positivity
  let u := fun k=>otherMiddleMass F η θ (n k) (J k)/D k
  let v := fun k=>Real.exp (upperLogScale (J k)-(J k:ℝ))/D k
  have hu : Tendsto u atTop (𝓝 0) := all_other_physical_model_mass_window hF hη hθ hθ₁
  have hv : Tendsto v atTop (𝓝 0) := discarded_relative_to_selected hF hη
  have htotal : Tendsto (fun k=>(1+e)*u k+v k) atTop (𝓝 0) := by simpa only [mul_zero,add_zero] using (hu.const_mul (1+e)).add hv
  have hfar := htotal.eventually_lt_const (half_pos hε)
  filter_upwards [hJ.eventually (head e he),hc,hJ.eventually tail,(prescribed_other_mass hF hη).1,hfar] with k hk hmid htail hne hfar
  have hD : 0<D k := norm_pos_iff.mpr hne
  have hfull := whole_jet_comparison hF η he.le (J k) k dec hk hmid
  have hcost := hfull.trans (add_le_add le_rfl htail)
  have hl : ‖boundaryJet F η (J k)-M k‖/D k ≤ e+(1+e)*u k+v k := by
    have heq : (e*D k+(1+e)*otherMiddleMass F η θ (n k) (J k)+Real.exp (upperLogScale (J k)-(J k:ℝ)))/D k=e+(1+e)*u k+v k := by
      dsimp only [u,v]
      field_simp
    exact (div_le_div_of_nonneg_right hcost hD.le).trans_eq heq
  change dist (boundaryJet F η (J k)/M k) 1<ε
  rw [dist_eq_norm,div_sub_one hne,norm_div]
  change ‖boundaryJet F η (J k)-M k‖/D k<ε
  dsimp only [e] at hl hfar
  linarith only [hl,hfar,hε]

end
end LinIsing.UISDC.Negative
