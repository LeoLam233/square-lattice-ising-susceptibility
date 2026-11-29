import IsingCommon.UISDCLocalUniformModelLoss
import IsingCommon.UISDCLocalJetUpper
import IsingCommon.UISDCLocalInwardHolomorphy

/-! Compact-family form of (2171) and (2625–2627).  The estimate retains
the actual residue on each affine winding plane, the small and large
particle sums, and the analytic coefficient remainder. -/

namespace LinIsing.UISDC.Negative
noncomputable section
open BoundaryJets.Tails
open Set Filter Real Complex Metric BoundaryJets.Tails
open scoped Topology BigOperators Classical

theorem choose_common_cutoff {S K e : ℝ} (hS : 0<S) (hK : 0<K) (he : 0<e) :
    ∃ σ∈Ioc (0:ℝ) S,0<1-K*σ ∧ Real.log (1-K*σ)⁻¹≤e := by
  let σ := min S ((1-Real.exp (-e))/K)
  have hlt : Real.exp (-e)<1 := by rw [←Real.exp_zero];exact Real.exp_lt_exp.mpr (neg_lt_zero.mpr he)
  have hσ : 0<σ := lt_min hS (div_pos (sub_pos.mpr hlt) hK)
  have hs : K*σ≤1-Real.exp (-e) := by
    rw [mul_comm]
    exact (le_div_iff₀ hK).mp (min_le_right _ _)
  have hk : Real.exp (-e)≤1-K*σ := by linarith only [hs]
  have hk₀ := (Real.exp_pos _).trans_le hk
  refine ⟨σ,⟨hσ,min_le_left _ _⟩,hk₀,?_⟩
  rw [Real.log_inv]
  have h := Real.log_le_log (Real.exp_pos _) hk
  rw [Real.log_exp] at h
  linarith only [h]

/-- The number of permitted windings, the bounded center density, and
the exp(C n σ) factor all cost o(j) on the retained window. -/
theorem common_winding_overhead {θ A C σ e : ℝ} (hθ : 0<θ) (hC : 0<C)
    (hσ : 0<σ) (he : 0<e) :
    ∀ᶠ j : ℕ in atTop,1<j ∧ ∀ n : ℕ,middle θ n j →
      2*integerShape n≤j ∧
        Real.log (2*(n:ℝ)+3)+Real.log A+C*(n:ℝ)*σ≤e*(j:ℝ) := by
  let D := 6+|Real.log A|+C*σ
  have hD : 0<D := by dsimp only [D];positivity
  filter_upwards [full_middle_cost hθ (div_pos he hD) 2] with j hj
  refine ⟨hj.1,?_⟩
  intro n hn
  obtain ⟨h₂,ha,hcost⟩ := hj.2 n hn
  let N := (n:ℝ)
  let J := (j:ℝ)
  have hN : 2≤N := by dsimp only [N];exact_mod_cast h₂
  have hJ : 0<J := by dsimp only [J];exact_mod_cast (show 0<j by omega)
  have hNs : N≤N^2 := by nlinarith only [hN,sq_nonneg (N-1)]
  have hNs' : 1≤N^2 := by linarith only [hN,hNs]
  have hL : 0≤N*Real.log N := mul_nonneg (by linarith only [hN]) (Real.log_nonneg (by linarith only [hN]))
  have h₄ : 0≤N^4/J := div_nonneg (by positivity) hJ.le
  have hᵢ : 0≤J/N^2 := div_nonneg hJ.le (sq_nonneg N)
  have hs : N^2≤e/D*J := by
    change N^2+N*Real.log N+N^4/J+J/N^2≤e/D*J at hcost
    linarith only [hcost,hL,h₄,hᵢ]
  have hbound := mul_le_mul_of_nonneg_left hs hD.le
  rw [←mul_assoc,show D*(e/D)=e by field_simp] at hbound
  have hlog := Real.log_le_sub_one_of_pos (by linarith only [hN] : 0<2*N+3)
  have hA := (le_abs_self (Real.log A)).trans (le_mul_of_one_le_right (abs_nonneg _) hNs')
  have hcs := mul_le_mul_of_nonneg_left hNs (mul_nonneg hC.le hσ.le)
  dsimp only [D] at hbound
  exact ⟨ha,by nlinarith only [hlog,hbound,hNs,hNs',hA,hcs]⟩

theorem compact_winding_moduli {s : ℕ} {F : Family s} (hF : Admissible F)
    {V : Set (Fin s→ℂ)} (hV : IsCompact V) (hsub : V⊆parameterSet F) {K e : ℝ} (hK : 0<K) (he : 0<e) :
    ∃ S>0,∀ σ∈Ioc (0:ℝ) S,0<1-K*σ → Real.log (1-K*σ)⁻¹≤e/4 →
      ∀ θ>0,∀ᶠ j : ℕ in atTop,∀ η∈V,∀ r,selectedPoleOn F η r σ K →
        ∀ d : ℕ,Odd (d+1) → F.denominator∣d+1 → middle θ (d+1) j →
          windingModuli F η r σ j d≤Real.exp (upperLogScale j+e*(j:ℝ)) := by
  obtain ⟨S,hS,c,hc,C,hC,hwind⟩ := uniform_winding_bounds hF hV hsub hK
  obtain ⟨U,hU,hU'⟩ := uniform_center_constants hF
  let sφ := Real.sin (phase F)
  have hφ : 0<sφ := admissible_sine_pos hF
  let A := U/(2*c*sφ)
  have hA : 0<A := by dsimp only [A];positivity
  refine ⟨S,hS,?_⟩
  intro σ hσ hk hlog θ hθ
  let l := (1-K*σ)⁻¹
  have hl : 0<l := inv_pos.mpr hk
  have he₄ : 0<e/4 := by positivity
  filter_upwards [common_winding_overhead (A:=A) hθ hC hσ.1 he₄,compact_neutral_model_upper hF hθ he₄] with j hcost hmodel
  intro η hη r hsel d ho hd hm
  let n := d+1
  let N := (n:ℝ)
  let J := (j:ℝ)
  let P := Real.exp (upperLogScale j+(e/4)*J)
  let W := (transferLiftIndices d).filter (fun k=>windingMass d k<σ)
  obtain ⟨ha,hbase⟩ := hcost.2 n hm
  have hj : 1<j := hcost.1
  have hJ : 1<J := by dsimp only [J];exact_mod_cast hj
  have hN : 0<N := by dsimp [N,n];positivity
  have hα : alpha n≤J := by rw [←odd_integer_shape ho];change (integerShape n:ℝ)≤(j:ℝ);exact_mod_cast (show integerShape n≤j by omega)
  have hα' : alpha n<J+1 := by linarith only [hα]
  have hB : 0<‖F.chart 0 η‖ := norm_pos_iff.mpr (Complex.slitPlane_ne_zero (admissible_chart_slit hF (hsub hη)))
  have ht : 0<neutralTau n := by unfold neutralTau;positivity
  have hM : 0<neutralModel F η n j := model_amplitude_positive (Nat.succ_pos d) hα' hφ hB zero_lt_one ht
  have hb : ‖F.chart 0 η‖/(2*c*sφ)≤A := div_le_div_of_nonneg_right (hU' η (hsub hη)).1 (by positivity)
  have hP : 0<P := Real.exp_pos _
  have hcoef : ‖F.chart 0 η‖/(2*c*sφ)*neutralModel F η n j≤A*P :=
    mul_le_mul hb (hmodel η (hsub hη) n ho hm) hM.le hA.le
  let G := A*P*Real.exp (C*N*σ)*l^(j+1)
  have hG : 0<G := by dsimp only [G];positivity
  have hloc (k : ℤ) : ‖physicalWindingPole F η r σ j d k‖≤G := by
    have hk' : (1:ℤ)≤|oddLift k| := by
      unfold oddLift
      rcases le_or_gt 0 k with h|h
      · rw [abs_of_nonneg (by omega)];omega
      · rw [abs_of_neg (by omega)];omega
    have hpow := Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hk' : (1:ℝ)≤|(oddLift k:ℝ)|)
      (by linarith only [hα'] : -2*(J+1-alpha n)≤0)
    have h := (hwind η hη σ hσ r hsel d ho hd j k).1 hα'
    rw [neutral_winding_comparison hF (hsub hη) σ K c C hk j k] at h
    apply h.trans
    have hbase' : 0≤‖F.chart 0 η‖/(2*c*sφ)*neutralModel F η n j*Real.exp (C*N*σ)*l^(j+1) := by positivity
    exact (mul_le_of_le_one_right hbase' hpow).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hcoef (Real.exp_nonneg _)) (pow_nonneg hl.le _))
  have hcW : (W.card:ℝ)≤2*N+3 := by
    have hsubW := Finset.card_le_card (Finset.filter_subset (fun k=>windingMass d k<σ) (transferLiftIndices d))
    have hcount : (transferLiftIndices d).card=2*d+5 := by rw [transferLiftIndices,Int.card_Icc];omega
    rw [hcount] at hsubW
    exact (Nat.cast_le.mpr hsubW).trans_eq (by dsimp only [N,n];push_cast;ring)
  have hscale : (2*N+3)*G≤Real.exp (upperLogScale j+e*J) := by
    apply (Real.log_le_log_iff (by positivity) (Real.exp_pos _)).mp
    dsimp only [G]
    rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
      Real.log_pow,Real.log_mul (by positivity) (by positivity),Real.log_exp,Real.log_mul hA.ne' hP.ne',
      show Real.log P=upperLogScale j+e/4*J from Real.log_exp _,Real.log_exp]
    push_cast
    have heJ : e/4≤e/4*J := le_mul_of_one_le_right he₄.le hJ.le
    have hlog' := mul_le_mul_of_nonneg_left hlog (by linarith only [hJ] : 0≤J+1)
    change (J+1)*Real.log l≤(J+1)*(e/4) at hlog'
    change Real.log (2*N+3)+Real.log A+C*N*σ≤e/4*J at hbase
    change Real.log (2*N+3)+(Real.log A+(upperLogScale j+e/4*J)+C*N*σ+(J+1)*Real.log l)≤_
    linarith only [hbase,heJ,hlog']
  calc
    windingModuli F η r σ j d≤∑ _k∈W,G := Finset.sum_le_sum (fun k _=>hloc k)
    _=(W.card:ℝ)*G := by simp only [Finset.sum_const,nsmul_eq_mul]
    _≤(2*N+3)*G := mul_le_mul_of_nonneg_right hcW hG.le
    _≤_ := hscale

theorem compact_physical_jet_upper {s : ℕ} {F : Family s} (hF : Admissible F)
    {V : Set (Fin s→ℂ)} (hV : IsCompact V) (hsub : V⊆parameterSet F) {e : ℝ} (he : 0<e) :
    ∀ᶠ j : ℕ in atTop,∀ η∈V,‖boundaryJet F η j‖≤Real.exp (upperLogScale j+e*(j:ℝ)) := by
  classical
  obtain ⟨r,_,K,hK,S₀,hS₀,hd₀⟩ := uniform_discarded_modes hF hV hsub
  let a := e/2
  have ha : 0<a := half_pos he
  obtain ⟨S₁,hS₁,hm₀⟩ := compact_winding_moduli hF hV hsub hK ha
  obtain ⟨σ,hσ,hk,hlog⟩ := choose_common_cutoff (lt_min hS₀ hS₁) hK (show 0<a/4 by positivity)
  have hs₀ : σ∈Ioc (0:ℝ) S₀ := ⟨hσ.1,hσ.2.trans (min_le_left _ _)⟩
  have hs₁ : σ∈Ioc (0:ℝ) S₁ := ⟨hσ.1,hσ.2.trans (min_le_right _ _)⟩
  obtain ⟨θ,hθ,_,hrep,hres⟩ := hd₀ σ hs₀
  let p := F.denominator
  let n := resonantParticle p
  have hp : 0<p := by have hh := hF.1;change 0<F.denominator;omega
  filter_upwards [hm₀ σ hs₁ hk hlog θ hθ,hres,retained_count_le_eventually hθ,
    linear_count_absorbed ha] with j hhead hrest hcount hlin η hη
  obtain ⟨hsel,hdec⟩ := hrep η hη
  obtain ⟨hs,heq,hterm⟩ := hdec j
  let J := (j:ℝ)
  let A := fun k : ℕ=>truePoleCoefficient F η r σ j (n k-1)
  let H := fun k : ℕ=>if middle θ (n k) j then ‖A k‖ else 0
  let R := trueAnalyticRemainder F η r σ j
  let P := Real.exp (upperLogScale j+a*J)
  have hP : 0<P := Real.exp_pos _
  have hsplit := retained_and_discarded_bound (θ:=θ) (j:=j) hp (le_refl (0:ℝ)) A A hs (fun _=>False)
    (fun k _=>by rw [sub_self,norm_zero,zero_mul])
  simp only [ite_false,not_false_eq_true,true_and,add_zero,one_mul] at hsplit
  change ‖∑' k,A k‖≤(∑' k,H k)+discardedModeMass F η r σ θ j at hsplit
  have hfinite := (retained_grid_mass hp (θ:=θ) (j:=j) A (fun _=>False)).2
  simp only [not_false_eq_true,true_and] at hfinite
  change (∑' k,H k)=∑ k∈Finset.range (retainedCount θ j),H k at hfinite
  have hsingle (k : ℕ) : H k≤P := by
    by_cases hm : middle θ (n k) j
    · have hn : 0<n k := Nat.mul_pos hp (by omega : 0<2*k+1)
      let d := n k-1
      have hdn : d+1=n k := Nat.sub_add_cancel (Nat.succ_le_of_lt hn)
      have ho : Odd (d+1) := hdn.symm ▸ (show Odd (n k) from resonant_odd hF.2.1 k)
      have hdv : F.denominator∣d+1 := hdn.symm ▸ (show F.denominator∣n k from dvd_mul_right _ _)
      have hwhole := hhead η hη r hsel d ho hdv (hdn.symm ▸ hm)
      have hA := hterm k
      change A k=∑ u∈(transferLiftIndices d).filter (fun u=>windingMass d u<σ),physicalWindingPole F η r σ j d u at hA
      change (if middle θ (n k) j then ‖A k‖ else 0)≤P
      rw [ite_eq_left hm,hA]
      exact (norm_sum_le _ _).trans hwhole
    · change (if middle θ (n k) j then ‖A k‖ else 0)≤P
      simpa only [ite_eq_right hm] using hP.le
  have Hbd : (∑' k,H k)≤(J+1)*P := by
    rw [hfinite]
    calc
      _≤∑ _k∈Finset.range (retainedCount θ j),P := Finset.sum_le_sum (fun k _=>hsingle k)
      _=(retainedCount θ j:ℝ)*P := by simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
      _≤_ := mul_le_mul_of_nonneg_right (by dsimp only [J];exact_mod_cast hcount) hP.le
  have htail : discardedModeMass F η r σ θ j+‖R‖≤P := (hrest η hη).trans (Real.exp_le_exp.mpr (by
    change upperLogScale j-J≤upperLogScale j+a*J
    linarith only [show 0≤J from Nat.cast_nonneg _,mul_nonneg ha.le (show 0≤J from Nat.cast_nonneg _)]))
  have htot : ‖boundaryJet F η j‖≤(2*(J+1)+1)*P := by
    rw [heq]
    change ‖(∑' k,A k)+R‖≤_
    have hpos : 0≤(J+1)*P := mul_nonneg (by dsimp only [J];positivity) hP.le
    exact (norm_add_le _ _).trans (by nlinarith only [hsplit,Hbd,htail,hpos])
  exact htot.trans ((mul_le_mul_of_nonneg_right hlin hP.le).trans_eq (by
    dsimp only [P,a,J];rw [←Real.exp_add];congr 1;ring))

/-- The family uniform upper estimate, same-sequence jet asymptotics, and
the obstruction to every accumulating inward component. -/
theorem physical_negative_indicator : negativeIndicatorTarget := by
  intro s F hF V hV hsub
  obtain ⟨r,hr,hF₀,hg⟩ := physical_inward_holomorphy hF hV hsub
  refine ⟨⟨r,hr,hF₀,?_⟩,fun _e he=>compact_physical_jet_upper hF hV hsub he,?_⟩
  · intro η hη
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hg η hη
    exact ⟨h₁,h₂,h₃,h₄,physical_no_component_extension hF (hsub hη) hr⟩
  · exact fun η hη=>⟨physical_indicator_individual hF (hsub hη),(physical_same_sequence s F hF η (hsub hη)).2⟩

end
end LinIsing.UISDC.Negative
