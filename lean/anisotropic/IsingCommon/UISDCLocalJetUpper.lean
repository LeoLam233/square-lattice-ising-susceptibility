import IsingCommon.UISDCLocalFullPrescribedCoefficient
import IsingCommon.UISDCLocalComponentExtension

/-! Consequences of the full retained and discarded estimates.
The upper estimate in this file is for one physical family member.
Compact-family constants have a separate quantified obligation. -/
namespace LinIsing.UISDC.Negative
noncomputable section
open Set Filter
open scoped Topology BigOperators Classical

theorem retained_count_le_eventually {θ : ℝ} (hθ : 0<θ) :
    ∀ᶠ j : ℕ in atTop,retainedCount θ j≤j+1 := by
  have hL := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop (max 1 θ⁻¹)
  filter_upwards [hL,eventually_ge_atTop (1:ℕ)] with j hL hj
  let J := (j:ℝ)
  let L := Real.log J
  have hJ : (1:ℝ)≤j := by exact_mod_cast hj
  have hL₁ : 0<L := zero_lt_one.trans_le ((le_max_left _ _).trans hL)
  have hθL : (1:ℝ)≤θ*L := by
    calc
      (1:ℝ)=θ*θ⁻¹ := (mul_inv_cancel₀ hθ.ne').symm
      _≤θ*L := mul_le_mul_of_nonneg_left ((le_max_right _ _).trans hL) hθ.le
  have hR : (J/L)/θ≤J := (div_le_iff₀ hθ).mpr ((div_le_iff₀ hL₁).mpr (by
    have h := mul_le_mul_of_nonneg_left hθL (Nat.cast_nonneg j)
    change J≤J*θ*L
    nlinarith only [h]))
  have hq : Real.sqrt ((J/L)/θ)≤J := by
    apply (Real.sqrt_le_iff).mpr
    exact ⟨Nat.cast_nonneg _,hR.trans (by change (j:ℝ)≤(j:ℝ)^2;nlinarith only [hJ,sq_nonneg ((j:ℝ)-1)])⟩
  exact Nat.add_le_add_right (Nat.ceil_le.mpr hq) 1

theorem linear_count_absorbed {a : ℝ} (ha : 0<a) :
    ∀ᶠ j : ℕ in atTop, 2*((j:ℝ)+1)+1≤Real.exp (a*j) := by
  have hl := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop (max 2 (16/a^2))
  filter_upwards [hl] with j hj
  have hJ := (le_max_left _ _).trans hj
  have h₁ := (div_le_iff₀ (sq_pos_of_pos ha)).mp ((le_max_right _ _).trans hj)
  have h₂ := mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg j)
  have H := Real.add_one_le_exp (a*(j:ℝ)/2)
  have hsq := pow_le_pow_left₀ (by positivity : 0≤a*(j:ℝ)/2+1) H 2
  rw [show Real.exp (a*(j:ℝ)/2)^2=Real.exp (a*j) by rw [pow_two,←Real.exp_add,add_halves]] at hsq
  nlinarith only [hJ,h₂,hsq,mul_nonneg ha.le (Nat.cast_nonneg j)]

theorem physical_all_j_individual {s : ℕ} {F : Family s} (hF : Admissible F) {η : Fin s→ℂ}
    (hη : η∈parameterSet F) {e : ℝ} (he : 0<e) :
    ∀ᶠ j : ℕ in atTop,‖boundaryJet F η j‖≤Real.exp (upperLogScale j+e*(j:ℝ)) := by
  classical
  obtain ⟨r,_,_,_,σ,_,θ,hθ,_,_,dec,head,tail⟩ := physical_full_middle_estimate hF hη
  let p := F.denominator
  let n := resonantParticle p
  have hp : 0<p := by have hh := hF.1;change 0<F.denominator;omega
  have a := half_pos he
  filter_upwards [head 1 zero_lt_one,tail,all_middle_models_upper hF hη hθ a,retained_count_le_eventually hθ,
    linear_count_absorbed a] with j hh ht hm hnum hcnt
  let A := fun k : ℕ=>truePoleCoefficient F η r σ j (n k-1)
  let M := fun k : ℕ=>model F η (n k) j
  let P := Real.exp (upperLogScale j+e/2*(j:ℝ))
  let v := fun k : ℕ=>if middle θ (n k) j then ‖M k‖ else 0
  let R := trueAnalyticRemainder F η r σ j
  obtain ⟨hs,heq,_⟩ := dec j
  have hboth := retained_and_discarded_bound hp zero_le_one A M hs (fun _=>False) hh
  simp only [ite_false,not_false_eq_true,true_and,one_add_one_eq_two] at hboth
  change ‖∑' k,A k‖≤2*(∑' k,v k)+discardedModeMass F η r σ θ j at hboth
  have hfinite := (retained_grid_mass hp (θ:=θ) (j:=j) M (fun _=>False)).2
  simp only [not_false_eq_true,true_and] at hfinite
  change (∑' k,v k)=∑ k∈Finset.range (retainedCount θ j),v k at hfinite
  have hP := Real.exp_pos (upperLogScale j+e/2*(j:ℝ))
  have hv : (∑' k,v k)≤((j:ℝ)+1)*P := by
    rw [hfinite]
    calc
      _≤∑ _k∈Finset.range (retainedCount θ j),P := Finset.sum_le_sum (fun k _=>by
        dsimp only [v]
        split_ifs with h
        · exact hm _ (resonant_odd hF.2.1 k) h
        · exact hP.le)
      _=(retainedCount θ j:ℝ)*P := by simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
      _≤_ := mul_le_mul_of_nonneg_right (by exact_mod_cast hnum : (retainedCount θ j:ℝ)≤(j:ℝ)+1) hP.le
  have hrest : discardedModeMass F η r σ θ j+‖R‖≤P := ht.trans (Real.exp_le_exp.mpr (by
    nlinarith only [Nat.cast_nonneg (α:=ℝ) j,mul_nonneg a.le (Nat.cast_nonneg j)]))
  have hbound : ‖boundaryJet F η j‖≤(2*((j:ℝ)+1)+1)*P := by
    rw [heq];change ‖(∑' k,A k)+R‖≤_
    exact (norm_add_le _ _).trans (by nlinarith only [hboth,hv,hrest])
  exact hbound.trans ((mul_le_mul_of_nonneg_right hcnt hP.le).trans_eq (by
    rw [←Real.exp_add];congr 1;ring))

theorem component_forces_zero_type {s : ℕ} {F : Family s} (hF : Admissible F) {η : Fin s→ℂ}
    (hη : η∈parameterSet F) {r : ℝ} (hr : 0<r)
    (ext : ExtendsOnComponent (full F η) (inwardDomain F η r) 0) :
    Tendsto (fun j : ℕ=>weight j*‖boundaryJet F η j‖^(1/(j:ℝ))) atTop (𝓝 0) := by
  obtain ⟨R,hR,M,hM,hbound⟩ := physical_component_jet_bound hF hη hr ext
  have hN := tendsto_natCast_atTop_atTop (R:=ℝ)
  have hw : Tendsto weight atTop (𝓝 0) := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hN
  have hinv : Tendsto (fun j : ℕ=>1/(j:ℝ)) atTop (𝓝 0) := by simpa only [one_div,Function.comp_def] using tendsto_inv_atTop_zero.comp hN
  have hp := (tendsto_const_nhds (x:=M)).rpow hinv (Or.inl hM.ne')
  have hlim : Tendsto (fun j : ℕ=>weight j*(R⁻¹*M^(1/(j:ℝ)))) atTop (𝓝 0) := by simpa using hw.mul (hp.const_mul R⁻¹)
  apply squeeze_zero' _ _ hlim
  · filter_upwards [eventually_ge_atTop (1:ℕ)] with j hj
    exact mul_nonneg (div_nonneg (Real.log_nonneg (by exact_mod_cast hj)) (Nat.cast_nonneg _)) (Real.rpow_nonneg (norm_nonneg _) _)
  filter_upwards [eventually_ge_atTop (1:ℕ)] with j hj
  have hJ : 0<(j:ℝ) := by exact_mod_cast (show 0<j from hj)
  have hwr : 0≤weight j := div_nonneg (Real.log_nonneg (by exact_mod_cast hj)) hJ.le
  apply mul_le_mul_of_nonneg_left _ hwr
  have he : (R⁻¹^j)^(1/(j:ℝ))=R⁻¹ := by
    rw [←Real.rpow_natCast,←Real.rpow_mul (inv_nonneg.mpr hR.le),show (j:ℝ)*(1/(j:ℝ))=1 by field_simp,Real.rpow_one]
  exact (Real.rpow_le_rpow (norm_nonneg _) (hbound j) (one_div_nonneg.mpr hJ.le)).trans_eq
    (by rw [Real.mul_rpow (by positivity) hM.le,he])

theorem physical_no_component_extension {s : ℕ} {F : Family s} (hF : Admissible F)
    {η : Fin s→ℂ} (hη : η∈parameterSet F) {r : ℝ} (hr : 0<r) :
    ¬ExtendsOnComponent (full F η) (inwardDomain F η r) 0 := by
  intro h
  obtain ⟨J,_,_,_,_,hJ,_,_,_,_,_,hseq⟩ := complete_jet_on_prescribed_sequence hF hη
  have he := tendsto_nhds_unique ((component_forces_zero_type hF hη hr h).comp hJ) hseq
  have hp : 0 < indicatorConstant := by unfold indicatorConstant;positivity
  exact hp.ne' he.symm

theorem physical_indicator_individual {s : ℕ} {F : Family s} (hF : Admissible F)
    {η : Fin s→ℂ} (hη : η∈parameterSet F) :
    indicator (boundaryJet F η)=indicatorConstant := by
  let u := fun j : ℕ=>weight j*‖boundaryJet F η j‖^(1/(j:ℝ))
  let c := indicatorConstant
  have hupper (e : ℝ) (he : 0<e) : ∀ᶠ j : ℕ in atTop,u j≤c*Real.exp e := by
    filter_upwards [physical_all_j_individual hF hη he,eventually_ge_atTop (2:ℕ)] with j hj h2
    have hJ : 0<(j:ℝ) := by exact_mod_cast (show 0<j by omega)
    have hw : 0≤weight j := div_nonneg (Real.log_nonneg (by exact_mod_cast (show 1≤j by omega))) hJ.le
    rw [←weighted_exponential_scale (by omega : 1<j) e]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hj (one_div_nonneg.mpr hJ.le)) hw
  have hbounded := isBoundedUnder_of_eventually_le (hupper 1 zero_lt_one)
  have hnonneg : ∀ᶠ j : ℕ in atTop,0≤u j := by
    filter_upwards [eventually_ge_atTop (1:ℕ)] with j hj
    exact mul_nonneg (div_nonneg (Real.log_nonneg (by exact_mod_cast hj)) (Nat.cast_nonneg _))
      (Real.rpow_nonneg (norm_nonneg _) _)
  have hcob := (isBoundedUnder_of_eventually_ge hnonneg).isCoboundedUnder_le
  change limsup u atTop=c
  apply le_antisymm
  · have hconst : Tendsto (fun e : ℝ=>c*Real.exp e) (𝓝[>] 0) (𝓝 c) := by
      have H := (Real.continuous_exp.tendsto (0:ℝ)).mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
      simpa only [Real.exp_zero,mul_one] using H.const_mul c
    apply ge_of_tendsto hconst
    filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with e he
    exact limsup_le_of_le hcob (hupper e he)
  · obtain ⟨J,_,_,_,_,hJ,_,_,_,_,_,hseq⟩ := complete_jet_on_prescribed_sequence hF hη
    apply le_limsup_of_le hbounded
    intro b hb
    exact le_of_tendsto hseq (hJ.eventually hb)

end
end LinIsing.UISDC.Negative
