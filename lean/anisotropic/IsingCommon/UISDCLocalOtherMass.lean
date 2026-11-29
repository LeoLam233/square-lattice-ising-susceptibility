import IsingCommon.UISDCLocalPrescribedLoss

/-! Every other retained physical model has total modulus o(|M(n,J)|)
at the same prescribed J. The retained window is finite. Its cardinal
loss is absorbed by the explicit Gaussian suppression and spacing 2p. -/
namespace LinIsing.UISDC.Negative
noncomputable section
open Set Filter BoundaryJets.NegativeEdge
open scoped Topology BigOperators

theorem resonant_gap {p : ℕ} (hp : 3≤p) {k l : ℕ} (h : l≠k) :
    (6:ℝ)≤|(resonantParticle p l:ℝ)-(resonantParticle p k:ℝ)| := by
  have hmono := resonant_strict (by omega : 0<p)
  rcases lt_or_gt_of_ne h with hlt|hgt
  · have hdist := hmono.monotone (by omega : l+1≤k)
    rw [resonant_step] at hdist
    have hgap : resonantParticle p l+6≤resonantParticle p k := by omega
    have hg : (resonantParticle p l:ℝ)+6≤(resonantParticle p k:ℝ) := by exact_mod_cast hgap
    rw [abs_of_nonpos (by linarith)]
    linarith
  · have hdist := hmono.monotone (by omega : k+1≤l)
    rw [resonant_step] at hdist
    have hgap : resonantParticle p k+6≤resonantParticle p l := by omega
    have hg : (resonantParticle p k:ℝ)+6≤(resonantParticle p l:ℝ) := by exact_mod_cast hgap
    rw [abs_of_nonneg (by linarith)]
    linarith

theorem off_center_ratio_bound {a b : ℂ} {j C D : ℝ} (hj : 1≤j) (hD : 6≤|D|)
    (hL : 8*|C|≤Real.log j)
    (h : Real.log ‖a‖-Real.log ‖b‖ ≤ -(1/4)*D^2*Real.log j+C*|D|) :
    ‖a‖/‖b‖≤1/j^2 := by
  have hjp : 0<j := zero_lt_one.trans_le hj
  by_cases ha : a=0
  · simp only [ha,norm_zero,zero_div]
    positivity
  by_cases hb : b=0
  · simp only [hb,norm_zero,div_zero]
    positivity
  have hx := norm_pos_iff.mpr ha
  have hy := norm_pos_iff.mpr hb
  have hLp := Real.log_nonneg hj
  have hcoef : C≤Real.log j/8 := by linarith [le_abs_self C]
  have hd := abs_nonneg D
  have hsmall : |D|≤|D|^2 := by nlinarith [hD]
  have hsq : 16≤|D|^2 := by nlinarith [hD]
  have hC := mul_le_mul_of_nonneg_right hcoef hd
  have hm := mul_le_mul_of_nonneg_left hsmall (div_nonneg hLp (by norm_num : (0:ℝ)≤8))
  have hbig := mul_le_mul_of_nonneg_right hsq hLp
  have hs : Real.log ‖a‖-Real.log ‖b‖ ≤ -2*Real.log j := by
    rw [sq_abs] at hm hbig
    nlinarith
  apply (Real.log_le_log_iff (div_pos hx hy) (by positivity : 0<1/j^2)).mp
  rw [Real.log_div hx.ne' hy.ne',Real.log_div one_ne_zero (pow_ne_zero _ hjp.ne'),Real.log_one,Real.log_pow]
  norm_num
  linarith only [hs]

theorem all_other_physical_model_mass {d : ℕ} {F : Family d} (hF : Admissible F)
    {η : Fin d→ℂ} (hη : η∈parameterSet F) :
    let n := resonantParticle F.denominator
    let J := fun k => nearestSaddleOrder (centerConstant F η) (n k)
    Tendsto (fun k => otherMiddleMass F η (1/16) (n k) (J k)/‖model F η (n k) (J k)‖)
      atTop (𝓝 0) := by
  classical
  let p := F.denominator
  let n := resonantParticle p
  let J := fun k => nearestSaddleOrder (centerConstant F η) (n k)
  obtain ⟨C,hq⟩ := prescribed_quadratic_loss hF hη
  have hJ := (prescribed_order_on_every_odd_multiple F hF η).1
  have hjR : Tendsto (fun k => (J k:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hJ
  have hinv := (tendsto_inv_atTop_zero.comp hjR)
  have hsum := hinv.add (hinv.pow 2)
  have hlimit : Tendsto (fun k => ((J k:ℝ)+1)/(J k:ℝ)^2) atTop (𝓝 0) := by
    apply (show Tendsto (fun k => (J k:ℝ)⁻¹+((J k:ℝ)⁻¹)^2) atTop (𝓝 0) by simpa using hsum).congr'
    filter_upwards [hJ.eventually_ge_atTop 1] with k hk
    have hpos : (0:ℝ)<J k := by exact_mod_cast hk
    field_simp
  apply squeeze_zero' _ _ hlimit
  · exact Eventually.of_forall (fun k => div_nonneg (tsum_nonneg (fun m => by split_ifs <;> positivity)) (norm_nonneg _))
  have hg := (Real.tendsto_log_atTop.comp hjR).eventually_ge_atTop (8*|C|)
  filter_upwards [hq,hJ.eventually (all_middle_orders_eventually 0),hg] with k hL hsc hlog
  let j := J k
  let D := ‖model F η (n k) j‖
  let w := fun m : ℕ =>
    if m ≠ n k ∧ Odd m ∧ p∣m ∧ middle (1/16) m j then ‖model F η m j‖ else 0
  have hj : (1:ℝ)≤j := by exact_mod_cast hsc.1
  have hjp : (0:ℝ)<j := zero_lt_one.trans_le hj
  have hfinite : ∑' m,w m=∑ m∈Finset.range (j+1),w m := by
    apply tsum_eq_sum
    intro m hm
    apply ite_eq_right
    rintro ⟨_,_,_,hM⟩
    have hsq : m^2≤j := by exact_mod_cast (hsc.2.2 m hM).2.1
    have hle : m≤m^2 := by
      by_cases hz : m=0
      · simp [hz]
      · rw [pow_two]
        exact Nat.le_mul_of_pos_right m (Nat.pos_of_ne_zero hz)
    exact hm (Finset.mem_range.mpr (by omega))
  have hw (m : ℕ) : w m/D≤1/(j:ℝ)^2 := by
    dsimp only [w]
    split_ifs with ht
    · rcases ht with ⟨hm,ho,hDiv,hM⟩
      obtain ⟨l,hl⟩ := all_odd_multiples ho hDiv
      have hne : l≠k := by intro h;apply hm;simpa [h,n,p] using hl
      have hgap := resonant_gap hF.1 hne
      change (6:ℝ)≤|(n l:ℝ)-(n k:ℝ)| at hgap
      change m=n l at hl
      rw [←hl] at hgap
      exact off_center_ratio_bound hj hgap hlog (hL m ho hDiv hM)
    · simpa only [zero_div] using (show (0:ℝ)≤1/(j:ℝ)^2 by positivity)
  change (∑' m,w m)/D≤((j:ℝ)+1)/(j:ℝ)^2
  rw [hfinite,Finset.sum_div]
  calc
    _ ≤ ∑ _m∈Finset.range (j+1), 1/(j:ℝ)^2 := Finset.sum_le_sum (fun m _ => hw m)
    _ = _ := by simp [div_eq_mul_inv]

end
end LinIsing.UISDC.Negative
