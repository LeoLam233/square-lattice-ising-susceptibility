import IsingCommon.UISDCLocalOddKernel

/-! The part at squared distance S≥σ is holomorphic through a disk
of radius c/n.  This estimate uses the actual full dispersion and
normalized fermionic density. -/
namespace LinIsing.UISDC.Negative
noncomputable section
open Set Filter Complex Metric
open scoped Topology BigOperators

theorem physical_zero_gap_continuation {s : ℕ} {F : Family s} (hF : Admissible F)
    {K : Set (Fin s→ℂ)} (hK : IsCompact K) (hsub : K⊆parameterSet F) :
    ∃ r>0,∃ C>0,∃ b>0,∀ η∈K,∀ n : ℕ,∀ q : Fin n→ℝ,(∀ i,|q i|≤Real.pi) →
      let G := fun z : ℂ => edgeGamma (phase F) (fun t => F.chart t η) z (fun i => (q i:ℂ))
      AnalyticOnNhd ℂ G (closedBall 0 r) ∧ ∀ z∈closedBall 0 r,
        b*(∑ i,q i^2)-(n:ℝ)*C*‖z‖≤(G z).re := by
  obtain ⟨r,hr,C,hC,hg⟩ := physical_global_dispersion hF hK hsub
  obtain ⟨R,hR,b,hb,hD⟩ := physical_inward_damping hF hK hsub
  refine ⟨r,hr,C,hC,b,hb,?_⟩
  intro η hη n q hq
  let g := fun i (z:ℂ) => edgeDispersion (phase F) (fun t => F.chart t η) z (q i:ℂ)
  have hi (i : Fin n) := hg η hη (q i) (hq i)
  refine ⟨fun z hz => Finset.analyticAt_fun_sum Finset.univ (fun i _ => (hi i).1 z hz),?_⟩
  intro z hz
  have h₀ := mem_closedBall_self (x:=(0:ℂ)) hr.le
  have hl (i : Fin n) : b*(q i)^2≤(g i 0).re :=
    damping_at_endpoint hR ((hi i).1 0 h₀).continuousAt (fun e he he' => hD η hη e he he' (q i) (hq i))
  have hp (i : Fin n) : b*(q i)^2-C*‖z‖≤(g i z).re := by
    have H := (hi i).2.2 0 h₀ z hz
    rw [sub_zero] at H
    have hi := Complex.abs_re_le_norm (g i z-g i 0)
    rw [Complex.sub_re] at hi
    linarith only [hl i,hi,H,neg_abs_le ((g i z).re-(g i 0).re)]
  have hsum := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hp i)
  simp only [Finset.sum_sub_distrib,←Finset.mul_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hsum
  change b*(∑ i,q i^2)-(n:ℝ)*C*‖z‖≤(∑ i,g i z).re
  rw [Complex.re_sum,mul_assoc]
  simpa only [mul_left_comm C] using hsum

theorem physical_far_kernel {s : ℕ} {F : Family s} (hF : Admissible F)
    {K : Set (Fin s→ℂ)} (hK : IsCompact K) (hsub : K⊆parameterSet F) {σ : ℝ} (hσ : 0<σ) :
    ∃ r>0,∃ A>0,∃ κ>0,∃ C>0,∀ η∈K,∀ n : ℕ,0<n →
      ∀ q : Fin n→ℝ,(∀ i,|q i|≤Real.pi) → σ≤∑ i,q i^2 →
      let B := fun z => F.chart z η
      let G := fun z => edgeGamma (phase F) B z (fun i => (q i:ℂ))
      let H := fun z => edgeWeight (phase F) B (chosenLog F.logSheet (B z)) z (fun i => (q i:ℂ))
      AnalyticOnNhd ℂ (cothWeight G H) (closedBall 0 (r/(n:ℝ))) ∧
        ∀ z∈closedBall 0 (r/(n:ℝ)),‖cothWeight G H z‖≤C*(A^n*Real.exp (-κ*(n:ℝ)^2)) := by
  obtain ⟨R,hR,C,hC,b,hb,hg⟩ := physical_zero_gap_continuation hF hK hsub
  obtain ⟨W,hW,A,hA,κ,hκ,hw⟩ := physical_negative_gaussian hF hK hsub
  let c := b*σ/2
  let r := min (min W R) (c/C)
  have hc : 0<c := half_pos (mul_pos hb hσ)
  have hr : 0<r := lt_min (lt_min hW hR) (div_pos hc hC)
  refine ⟨r,hr,A,hA,κ,hκ,1+2/c,by positivity,?_⟩
  intro η hη n hn q hq hS
  let B := fun z => F.chart z η
  let G := fun z => edgeGamma (phase F) B z (fun i => (q i:ℂ))
  let H := fun z => edgeWeight (phase F) B (chosenLog F.logSheet (B z)) z (fun i => (q i:ℂ))
  obtain ⟨hG,hGb⟩ := hg η hη n q hq
  obtain ⟨hH,hHb⟩ := hw η hη n q hq
  have hN : (1:ℝ)≤n := by exact_mod_cast hn
  have hp := zero_lt_one.trans_le hN
  have hrs := (div_le_self hr.le hN).trans (min_le_left (min W R) (c/C))
  have hsmall {z : ℂ} (hz : z∈closedBall 0 (r/(n:ℝ))) : c≤(G z).re := by
    have hnz : ‖z‖≤r/(n:ℝ) := by simpa only [mem_closedBall,dist_zero_right] using hz
    have hT := (le_div_iff₀ hp).mp hnz
    have hC' : C*r≤c := by rw [mul_comm];exact (le_div_iff₀ hC).mp (min_le_right _ _)
    have h := hGb z (closedBall_subset_closedBall (hrs.trans (min_le_right _ _)) hz)
    change b*(∑ i,q i^2)-(n:ℝ)*C*‖z‖≤(G z).re at h
    dsimp only [c] at hC' ⊢
    linarith only [h,hC',mul_le_mul_of_nonneg_left hS hb.le,mul_le_mul_of_nonneg_left hT hC.le]
  constructor
  · intro z hz
    have h₁ := hG z (closedBall_subset_closedBall (hrs.trans (min_le_right _ _)) hz)
    have h₂ := hH z (closedBall_subset_closedBall (hrs.trans (min_le_left _ _)) hz)
    have he : AnalyticAt ℂ (fun w => exp (-G w)) z := h₁.neg.cexp
    exact ((analyticAt_const.add he).div (analyticAt_const.sub he) (coth_on_right_half (hc.trans_le (hsmall hz))).1).mul h₂
  · intro z hz
    have hh := hHb z (closedBall_subset_closedBall (hrs.trans (min_le_left _ _)) hz)
    have h₁ := (coth_on_right_half (hc.trans_le (hsmall hz))).2
    change ‖((1+exp (-G z))/(1-exp (-G z)))*H z‖≤_
    rw [norm_mul]
    exact mul_le_mul (h₁.trans (add_le_add_right (div_le_div_of_nonneg_left (by norm_num) hc (hsmall hz)) 1)) hh (norm_nonneg _) (by positivity)

end
end LinIsing.UISDC.Negative
