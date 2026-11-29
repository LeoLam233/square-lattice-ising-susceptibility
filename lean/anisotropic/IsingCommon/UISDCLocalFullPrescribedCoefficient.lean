import IsingCommon.UISDCLocalPrescribedRatio

/-! The signed full-coefficient ratio supplies the exact weighted indicator
on the same rounded saddle sequence, manuscript lines 2618–2625. -/
namespace LinIsing.UISDC.Negative
noncomputable section
open Set Filter BoundaryJets.NegativeEdge
open scoped Topology BigOperators

theorem weighted_exponential_scale {j : ℕ} (hj : 1<j) (u : ℝ) :
    weight j*(Real.exp (upperLogScale j+u*(j:ℝ)))^(1/(j:ℝ))=indicatorConstant*Real.exp u := by
  let J : ℝ := j
  let L := Real.log J
  have hJ₁ : 1<J := by dsimp only [J];exact_mod_cast hj
  have hJ : 0<J := zero_lt_one.trans hJ₁
  have hL : 0<L := Real.log_pos hJ₁
  have hπ : 0<4/Real.pi^2 := by positivity
  have hh : (upperLogScale j+u*J)*(1/J)=L-Real.log L+Real.log (4/Real.pi^2)-1+u := by
    change (J*(L-Real.log L+Real.log (4/Real.pi^2)-1)+u*J)*(1/J)=_
    field_simp
  change L/J*Real.exp (upperLogScale j+u*J)^(1/J)=indicatorConstant*Real.exp u
  rw [←Real.exp_mul,hh,Real.exp_add,Real.exp_sub,Real.exp_add,Real.exp_sub,
    Real.exp_log hL,Real.exp_log hπ]
  change L/J*(Real.exp (Real.log J)/L*(4/Real.pi^2)/Real.exp 1*Real.exp u)=
    4/(Real.exp 1*Real.pi^2)*Real.exp u
  rw [Real.exp_log hJ]
  field_simp

theorem selected_model_indicator {s : ℕ} {F : Family s} (hF : Admissible F) {η : Fin s→ℂ}
    (hη : η∈parameterSet F) :
    let n := resonantParticle F.denominator
    let J := fun k=>nearestSaddleOrder (centerConstant F η) (n k)
    Tendsto (fun k=>weight (J k)*‖model F η (n k) (J k)‖^(1/(J k:ℝ))) atTop (𝓝 indicatorConstant) := by
  let n := resonantParticle F.denominator
  let J := fun k=>nearestSaddleOrder (centerConstant F η) (n k)
  let u := fun k=>(logModel F η (n k) (J k)-upperLogScale (J k))/(J k:ℝ)
  have hzero : Tendsto u atTop (𝓝 0) := selected_log_model_attains hF hη
  have H := (Real.continuous_exp.continuousAt.tendsto.comp hzero).const_mul indicatorConstant
  apply (show Tendsto (fun k=>indicatorConstant*Real.exp (u k)) atTop (𝓝 indicatorConstant) by simpa using H).congr'
  filter_upwards [(prescribed_order_on_every_odd_multiple F hF η).1.eventually_ge_atTop 2,
    (prescribed_other_mass hF hη).1] with k hk hn
  change 2≤J k at hk
  have hJ : 0<(J k:ℝ) := by exact_mod_cast (show 0<J k by omega)
  have hcost : upperLogScale (J k)+u k*(J k:ℝ)=logModel F η (n k) (J k) := by
    dsimp only [u];field_simp;ring
  rw [←weighted_exponential_scale (by omega : 1<J k) (u k),hcost]
  exact congrArg (fun z : ℝ=>weight (J k)*z^(1/(J k:ℝ))) (Real.exp_log (norm_pos_iff.mpr hn))

theorem complete_jet_on_prescribed_sequence {s : ℕ} {F : Family s} (hF : Admissible F)
    {η : Fin s→ℂ} (hη : η∈parameterSet F) : SameSequence F η := by
  let n := resonantParticle F.denominator
  let c := centerConstant F η
  let J := fun k=>nearestSaddleOrder c (n k)
  let M := fun k=>model F η (n k) (J k)
  let R := fun k=>boundaryJet F η (J k)/M k
  obtain ⟨θ,hθ,hθ₁,hcen,hratio⟩ := full_prescribed_coefficient hF hη
  obtain ⟨hJ,hroot,hloc⟩ := prescribed_order_on_every_odd_multiple F hF η
  change Tendsto J atTop atTop at hJ
  obtain ⟨C,hloss⟩ := prescribed_quadratic_loss_window hF hη hθ hθ₁
  refine ⟨J,fun k=>realSaddleRoot c (n k),θ,hθ,hθ₁.trans_lt (by norm_num),hJ,?_,hloc,
    ⟨1/4,by norm_num,C,hloss⟩,all_other_physical_model_mass_window hF hη hθ hθ₁,hratio,?_⟩
  · filter_upwards [hroot,hcen] with k hk hθk
    exact ⟨hk.1,hk.2.1,hθk⟩
  have hnorm : Tendsto (fun k=>‖R k‖) atTop (𝓝 1) := by simpa only [norm_one] using hratio.norm
  have hinv : Tendsto (fun k=>1/(J k:ℝ)) atTop (𝓝 0) := by
    simpa only [one_div,Function.comp_def] using (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hJ))
  have hpow := hnorm.rpow hinv (Or.inl one_ne_zero)
  have hmod := selected_model_indicator hF hη
  apply (show Tendsto (fun k=>(weight (J k)*‖M k‖^(1/(J k:ℝ)))*‖R k‖^(1/(J k:ℝ)))
      atTop (𝓝 indicatorConstant) by simpa using hmod.mul hpow).congr'
  filter_upwards [(prescribed_other_mass hF hη).1] with k hne
  change M k≠0 at hne
  have hid : M k*R k=boundaryJet F η (J k) := by dsimp only [R];field_simp
  rw [mul_assoc,←Real.mul_rpow (norm_nonneg _) (norm_nonneg _),←norm_mul,hid]

/-- The calibrated target includes the actual inward convergence at every
fixed derivative order and all conclusions on one prescribed sequence. -/
theorem physical_same_sequence : sameSequenceTarget := by
  intro s F hF η hη
  obtain ⟨_,_,h⟩ := physical_boundary_jet_series hF (K:={η}) isCompact_singleton
    (singleton_subset_iff.mpr hη)
  refine ⟨?_,complete_jet_on_prescribed_sequence hF hη⟩
  intro j
  obtain ⟨_,_,ht,he⟩ := h η (mem_singleton _) j
  exact he.symm ▸ ht

end
end LinIsing.UISDC.Negative
