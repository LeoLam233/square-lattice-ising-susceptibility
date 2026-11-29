import IsingCommon.UISDCLocalRoughTube
import IsingCommon.UISDCLocalPhaseLattice

/-! Actual dispersion control |D_n|≤C(S+n|t|), permitting a common
small D disk in all small configurations and fixed-temperature c/n disks. -/
namespace LinIsing.UISDC.Negative
noncomputable section
open Set Filter Complex Metric
open scoped Topology BigOperators

theorem small_dispersion_norm {s : ℕ} {F : Family s} (hF : Admissible F) {η : Fin s→ℂ} (hη : η∈parameterSet F) :
    ∃ r>0,∃ σ>0,∃ C>0,∀ n : ℕ,0<n → ∀ q : Fin n→ℝ,
      let S := ∑ i,q i^2
      let G := fun z : ℂ => edgeGamma (phase F) (fun t => F.chart t η) z (fun i => (q i:ℂ))
      S<σ → AnalyticOnNhd ℂ G (closedBall 0 r) ∧ ∀ t∈closedBall 0 r,
        ‖G t+latticePhase F n‖≤C*(S+(n:ℝ)*‖t‖) := by
  let a := fderiv ℂ (roughScalar F η) (0,0) (1,0)
  obtain ⟨ha,r,hr,σ,hσ,B,hB,hh⟩ := rough_field_tube hF hη
  let C := B+2*‖a‖
  have hc : 0<C := add_pos_of_pos_of_nonneg hB (by positivity)
  refine ⟨r,hr,σ,hσ,C,hc,?_⟩
  intro n hn q
  let S := ∑ i,q i^2
  let f := smallAngleField F η q
  let G := fun z : ℂ => edgeGamma (phase F) (fun t => F.chart t η) z (fun i => (q i:ℂ))
  have hs₀ : 0≤S := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have hp : (0:ℝ)<n := by exact_mod_cast hn
  dsimp only
  intro hcut
  obtain ⟨hf,hD,h₀⟩ := hh n hn q hcut
  have he : G=fun z => (n:ℂ)*f z+(n:ℂ)*((phase F:ℂ)*I) := small_angle_gamma F η q hn
  refine ⟨?_,?_⟩
  · change AnalyticOnNhd ℂ G _
    rw [he]
    exact fun z hz => (analyticAt_const.mul (hf z hz)).add analyticAt_const
  · intro z hz
    have h := derivative_increment_bound hf hD (mem_closedBall_self hr.le) hz
    change ‖f z-f 0-a*(z-0)‖≤‖a‖/2*‖z-0‖ at h
    rw [sub_zero] at h
    have htr := norm_add_le (f z-f 0-a*z) (a*z)
    rw [sub_add_cancel,norm_mul] at htr
    have hz' := norm_add_le (f z-f 0) (f 0)
    rw [sub_add_cancel] at hz'
    change ‖G z+latticePhase F n‖≤_
    rw [he,latticePhase,add_neg_cancel_right,norm_mul,Complex.norm_natCast]
    have h₁ : (n:ℝ)*‖f 0‖≤B*S := by rw [mul_comm];exact (le_div_iff₀ hp).mp h₀
    have h₂ : ‖f z‖≤‖f 0‖+2*‖a‖*‖z‖ := by nlinarith only [h,htr,hz',mul_nonneg (norm_nonneg a) (norm_nonneg z)]
    dsimp only [C]
    nlinarith only [h₁,mul_le_mul_of_nonneg_left h₂ hp.le,mul_nonneg (norm_nonneg a) hs₀,
      mul_nonneg hB.le (mul_nonneg hp.le (norm_nonneg z))]

theorem small_field_uniform_disk {s : ℕ} {F : Family s} (hF : Admissible F) {η : Fin s→ℂ} (hη : η∈parameterSet F)
    {d : ℝ} (hd : 0<d) :
    ∃ a>0,∃ σ>0,∀ n : ℕ,0<n → ∀ q : Fin n→ℝ,(∑ i,q i^2)<σ →
      let G := fun z : ℂ => edgeGamma (phase F) (fun t => F.chart t η) z (fun i => (q i:ℂ))
      AnalyticOnNhd ℂ G (closedBall 0 (a/(n:ℝ))) ∧ ∀ t∈closedBall 0 (a/(n:ℝ)),
        ‖G t+latticePhase F n‖≤d := by
  obtain ⟨r,hr,σ,hσ,C,hC,h⟩ := small_dispersion_norm hF hη
  let v := d/(2*C)
  have hv : 0<v := div_pos hd (by positivity)
  refine ⟨min r v,lt_min hr hv,min σ v,lt_min hσ hv,?_⟩
  intro n hn q hcut
  have hn' : (1:ℝ)≤n := by exact_mod_cast hn
  have hpos := zero_lt_one.trans_le hn'
  have ha := (div_le_self (lt_min hr hv).le hn').trans (min_le_left r v)
  obtain ⟨hG,hGb⟩ := h n hn q (hcut.trans_le (min_le_left _ _))
  refine ⟨hG.mono (closedBall_subset_closedBall ha),?_⟩
  intro t ht
  have hb := hGb t (closedBall_subset_closedBall ha ht)
  have H := (le_div_iff₀ hpos).mp (mem_closedBall_iff_norm.mp ht)
  rw [sub_zero] at H
  have h₁ := (le_div_iff₀ (show 0<2*C by positivity)).mp (hcut.le.trans (min_le_right _ _))
  have h₂ := (le_div_iff₀ (show 0<2*C by positivity)).mp (H.trans (min_le_right r v))
  exact hb.trans (by linarith only [h₁,h₂])

theorem perturbed_lattice_denominator {u D : ℂ} {b : ℝ} (hb : 0<b) (hu : ‖u‖=1)
    (hgap : b≤‖1-u‖) (he : ‖exp (-D)-1‖≤b/2) :
    b/2≤‖1-u*exp (-D)‖ ∧ 1-u*exp (-D)≠0 ∧ ‖(1+u*exp (-D))/(1-u*exp (-D))‖≤1+4/b := by
  let Z := u*exp (-D)
  have H : ‖Z-u‖≤b/2 := by
    rw [show Z-u=u*(exp (-D)-1) by dsimp only [Z];ring,norm_mul,hu,one_mul]
    exact he
  have hnorm := norm_add_le (1-Z) (Z-u)
  rw [show 1-Z+(Z-u)=1-u by ring] at hnorm
  have h : b/2≤‖1-Z‖ := by linarith only [hnorm,hgap,H]
  have hn : 1-Z≠0 := norm_pos_iff.mp ((half_pos hb).trans_le h)
  refine ⟨h,hn,?_⟩
  change ‖(1+Z)/(1-Z)‖≤_
  rw [show (1+Z)/(1-Z)= -1+2/(1-Z) by field_simp;ring]
  calc _≤‖-(1:ℂ)‖+‖2/(1-Z)‖ := norm_add_le _ _
       _≤1+2/(b/2) := by rw [norm_neg,norm_one,norm_div,Complex.norm_ofNat];exact add_le_add_right (div_le_div_of_nonneg_left (by norm_num) (half_pos hb) h) 1
       _=_ := by field_simp;ring

end
end LinIsing.UISDC.Negative
