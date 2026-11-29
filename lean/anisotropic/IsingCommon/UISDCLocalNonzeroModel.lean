import IsingCommon.UISDCLocalOtherMass

/-! Nonvanishing in the actual Gamma range makes the selected model
and all relative-error statements genuine normalized complex quantities. -/
namespace LinIsing.UISDC.Negative
noncomputable section
open Set Filter Complex BoundaryJets.NegativeEdge
open scoped Topology

theorem physical_model_eventually_ne_zero {d : ℕ} {F : Family d} (hF : Admissible F)
    {η : Fin d→ℂ} (hη : η∈parameterSet F) :
    ∀ᶠ n : ℕ in atTop, Odd n → ∀ j : ℕ, integerShape n≤j → model F η n j≠0 := by
  let B := fun t : ℂ => F.chart t η
  have hB := admissible_chart_analytic hF hη
  have hB0 := Complex.slitPlane_ne_zero (admissible_chart_slit hF hη)
  have hb := IsingBulk.Anisotropic.NegativeDominance.tau_complex_tendsto_zero.eventually
    (hB.continuousAt.eventually_ne hB0)
  have hh := IsingBulk.Anisotropic.NegativeDominance.hessianFactor_eventually_nonzero B (phase F) hB
  filter_upwards [physical_model_integer_identification hF hη,hb,hh,eventually_ge_atTop (1:ℕ)]
    with n he hnB hnH hn ho j hj
  rw [he ho j]
  unfold IsingBulk.Anisotropic.NegativeDominance.physicalModel
  rw [IsingBulk.Anisotropic.NegativeDominance.model_factor_order]
  let b := B (tau n:ℂ)
  have hp := IsingBulk.Anisotropic.NegativeDominance.modelPrefactor_ne_zero b (chartRoot F.logSheet b)
    (IsingBulk.Anisotropic.NegativeDominance.hessianFactor b (Real.cos (phase F)) (Real.sin (phase F)) n)
    (Real.sin (phase F)) n hnB (chartRoot_ne F.logSheet b) hnH (admissible_sine_pos hF).ne' hn
  have ht : ((IsingBulk.Anisotropic.NegativeDominance.tau n:ℝ):ℂ)≠0 :=
    Complex.ofReal_ne_zero.mpr (IsingBulk.Anisotropic.NegativeDominance.tau_pos n hn).ne'
  have hgam := IsingBulk.Anisotropic.NegativeDominance.model_gamma_pos n j hj
  exact mul_ne_zero (mul_ne_zero hp (zpow_ne_zero _ ht)) (Complex.ofReal_ne_zero.mpr hgam.ne')

/-- The explicit same sequence has a genuinely nonzero denominator,
and the whole sum over other retained physical models is negligible. -/
theorem prescribed_other_mass {d : ℕ} {F : Family d} (hF : Admissible F)
    {η : Fin d→ℂ} (hη : η∈parameterSet F) :
    let n := resonantParticle F.denominator
    let J := fun k => nearestSaddleOrder (centerConstant F η) (n k)
    (∀ᶠ k in atTop,model F η (n k) (J k)≠0) ∧
    Tendsto (fun k => otherMiddleMass F η (1/16) (n k) (J k)/‖model F η (n k) (J k)‖)
      atTop (𝓝 0) := by
  refine ⟨?_,all_other_physical_model_mass hF hη⟩
  let n := resonantParticle F.denominator
  let J := fun k => nearestSaddleOrder (centerConstant F η) (n k)
  have hn := resonantParticle_tendsto (by have hp := hF.1;omega : 0<F.denominator)
  obtain ⟨hJ,hc,_⟩ := prescribed_order_on_every_odd_multiple F hF η
  filter_upwards [hn.eventually (physical_model_eventually_ne_zero hF hη),
    hJ.eventually (all_middle_orders_eventually 0),hc] with k hnonzero hsc hmid
  have hs := integer_shape_le_square (hsc.2.2 _ hmid.2.2.2).2.1
  exact hnonzero (resonant_odd hF.2.1 k) _ (by omega)

end
end LinIsing.UISDC.Negative
