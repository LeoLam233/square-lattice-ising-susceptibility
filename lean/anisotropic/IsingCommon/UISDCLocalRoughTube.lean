import IsingCommon.UISDCLocalRoughPoleSize

/-! The original zero-centered Rouché circle |t|=CS/n for every small
configuration with positive squared displacement. The simple root is
unique on a fixed larger disk and its divided factor stays nonzero there. -/
namespace LinIsing.UISDC.Negative
noncomputable section
open Set Filter Complex Metric
open scoped Topology BigOperators Interval

theorem rough_field_tube {s : ℕ} {F : Family s} (hF : Admissible F) {η : Fin s→ℂ} (hη : η∈parameterSet F) :
    let a := fderiv ℂ (roughScalar F η) (0,0) (1,0)
    a≠0 ∧ ∃ r>0,∃ σ>0,∃ C>0,∀ n : ℕ,0<n → ∀ q : Fin n→ℝ,
      let S := ∑ i,q i^2
      let f := smallAngleField F η q
      S<σ → AnalyticOnNhd ℂ f (closedBall (0:ℂ) r) ∧
        (∀ z∈closedBall (0:ℂ) r,‖deriv f z-a‖≤‖a‖/2) ∧ ‖f 0‖≤C*S/(n:ℝ) := by
  let g := roughScalar F η
  let a := fderiv ℂ g (0,0) (1,0)
  let D := fderiv ℂ g (0,0)
  have ha : a≠0 := by dsimp only [a,g];rw [(rough_scalar_origin hF hη).2];exact physical_origin_slope_ne hF hη
  obtain ⟨R,M,hR,hM,hA,_,hquad⟩ := analytic_phase_uniform_estimates (rough_scalar_origin hF hη).1 ha
  let r := R/2
  let σ := min R 1
  let C := M+‖D‖+1
  have hC : 0<C := by dsimp [C];positivity
  refine ⟨ha,r,half_pos hR,σ,lt_min hR zero_lt_one,C,hC,?_⟩
  intro n hn q
  let S := ∑ i,q i^2
  let m := meanLoss q
  let v := centeredLoss q
  let f := smallAngleField F η q
  let ξ := fun i => angleLoss (q i)
  dsimp only
  intro hcut
  have hs₀ : 0≤S := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hm := loss_moment_bounds hn q
  have hx (i) : 0≤ξ i := (angle_loss_bounds _).1
  have hxb (i) : ξ i≤S/2 := hm.2.2.2.2.2 i
  have hsum : (∑ i,ξ i)≤S/2 := by
    have h := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => (angle_loss_bounds (q i)).2.1)
    rwa [←Finset.sum_div] at h
  have he (i) : (m:ℂ)+v i=(ξ i:ℂ) := by dsimp only [m,v,centeredLoss,ξ];push_cast;ring
  have hnorm (i) : ‖(ξ i:ℂ)‖=ξ i := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hx i)]
  have hbox {z : ℂ} (hz : z∈closedBall 0 r) (i : Fin n) : (z,(m:ℂ)+v i)∈ball ((0:ℂ),(0:ℂ)) R := by
    rw [mem_ball,Prod.dist_eq,max_lt_iff,dist_zero_right,dist_zero_right,he,hnorm]
    have hz' : ‖z‖≤R/2 := by simpa only [mem_closedBall,dist_zero_right] using hz
    have hR' := hcut.trans_le (min_le_left R 1)
    exact ⟨lt_of_le_of_lt hz' (half_lt_self hR),lt_of_le_of_lt (hxb i) (by linarith)⟩
  have hzero : (0:ℂ)∈closedBall 0 r := mem_closedBall_self (half_pos hR).le
  have hhol : AnalyticOnNhd ℂ f (closedBall (0:ℂ) r) := by
    intro z hz
    apply AnalyticAt.div_const
    exact Finset.analyticAt_fun_sum Finset.univ (fun i _ => ((hA _ (hbox hz i)).1.comp_of_eq (f:=fun t : ℂ => (t,(m:ℂ)+v i)) (analyticAt_id.prod analyticAt_const) rfl).sub analyticAt_const)
  have hb (z : ℂ) (hz : z∈closedBall 0 r) : ‖deriv f z-a‖≤‖a‖/2 :=
    centeredPhaseAverage_deriv_close n g _ (m:ℂ) a v z hn (fun i => (hA _ (hbox hz i)).1.differentiableAt) (fun i => (hA _ (hbox hz i)).2)
  refine ⟨hhol,hb,?_⟩
  have hpt (i : Fin n) : ‖g (0,(m:ℂ)+v i)-(phase F:ℂ)*I‖≤C*ξ i := by
    let X : Prod ℂ ℂ := (0,(ξ i:ℂ))
    have hX : X∈ball ((0:ℂ),(0:ℂ)) R := by change ((0:ℂ),(ξ i:ℂ))∈_;rw [←he];exact hbox hzero i
    have hXnorm : ‖X‖=ξ i := by change max ‖(0:ℂ)‖ ‖(ξ i:ℂ)‖=ξ i;rw [norm_zero,hnorm,max_eq_right (hx i)]
    have hq := hquad _ (mem_ball_self hR) X hX
    have hsq : ξ i^2≤ξ i := by
      have hh := hcut.trans_le (min_le_right R 1)
      have hs : ξ i≤1 := by linarith only [hxb i,hh,hs₀]
      nlinarith only [mul_nonneg (hx i) (sub_nonneg.mpr hs)]
    have hf := D.le_opNorm X
    have hzero : ((0:ℂ),(0:ℂ))=(0:Prod ℂ ℂ) := rfl
    rw [hzero,sub_zero,hXnorm] at hq
    have hcenter : g (0:Prod ℂ ℂ)=(phase F:ℂ)*I := rough_scalar_diagonal hF η 0
    change ‖g X-g 0-D X‖≤M*ξ i^2 at hq
    rw [hcenter] at hq
    rw [hXnorm] at hf
    rw [he]
    have hh : ‖g X-(phase F:ℂ)*I‖≤‖g X-(phase F:ℂ)*I-D X‖+‖D X‖ := by simpa only [sub_add_cancel] using norm_add_le (g X-(phase F:ℂ)*I-D X) (D X)
    exact hh.trans (by dsimp only [C];nlinarith only [hf,hq,mul_le_mul_of_nonneg_left hsq hM.le,hx i])
  have hsum' := (norm_sum_le Finset.univ (fun i => g (0,(m:ℂ)+v i)-(phase F:ℂ)*I)).trans (Finset.sum_le_sum (fun i _ => hpt i))
  rw [←Finset.mul_sum] at hsum'
  change ‖(∑ i,(g (0,(m:ℂ)+v i)-(phase F:ℂ)*I))/(n:ℂ)‖≤C*S/(n:ℝ)
  rw [norm_div,Complex.norm_natCast]
  exact div_le_div_of_nonneg_right (hsum'.trans (mul_le_mul_of_nonneg_left (hsum.trans (by linarith only [hs₀])) hC.le)) (Nat.cast_nonneg n)

theorem physical_rough_rouche_circle {s : ℕ} {F : Family s} (hF : Admissible F) {η : Fin s→ℂ} (hη : η∈parameterSet F) :
    let a := fderiv ℂ (roughScalar F η) (0,0) (1,0)
    ∃ r>0,∃ σ>0,∃ K>0,∀ n : ℕ,0<n → ∀ q : Fin n→ℝ,
      let S := ∑ i,q i^2
      let f := smallAngleField F η q
      let R := K*S/(n:ℝ)
      0<S → S<σ → R<r ∧ AnalyticOnNhd ℂ f (closedBall 0 r) ∧
        (∀ z∈closedBall 0 r,‖deriv f z-a‖≤‖a‖/2) ∧
        (∮ z in C(0,R),deriv f z/f z)=2*(Real.pi:ℂ)*I ∧
        ∃ T∈ball (0:ℂ) R,f T=0 ∧ deriv f T≠0 ∧ ∀ z∈closedBall 0 r,f z=0 → z=T := by
  let a := fderiv ℂ (roughScalar F η) (0,0) (1,0)
  obtain ⟨ha,r,hr,σ,hσ,C,hC,h⟩ := rough_field_tube hF hη
  have ha' : 0<‖a‖ := norm_pos_iff.mpr ha
  let K := 4*C/‖a‖
  have hK : 0<K := by dsimp only [K];positivity
  refine ⟨r,hr,min σ (r/K),lt_min hσ (div_pos hr hK),K,hK,?_⟩
  intro n hn q
  let S := ∑ i,q i^2
  let R := K*S/(n:ℝ)
  dsimp only
  intro hS hcut
  have hN : (1:ℝ)≤n := by exact_mod_cast hn
  have hp := zero_lt_one.trans_le hN
  have hR : 0<R := div_pos (mul_pos hK hS) hp
  have hRS : K*S<r := by rw [mul_comm];exact (lt_div_iff₀ hK).mp (hcut.trans_le (min_le_right _ _))
  have hr' : R<r := (div_le_self (mul_nonneg hK.le hS.le) hN).trans_lt hRS
  obtain ⟨hhol,hD,h₀⟩ := h n hn q (hcut.trans_le (min_le_left _ _))
  have hh : C*S/(n:ℝ)<‖a‖*R/2 := by
    have he : ‖a‖*R/2=2*(C*S/(n:ℝ)) := by dsimp only [R,K];field_simp;ring
    rw [he]
    linarith only [div_pos (mul_pos hC hS) hp]
  obtain ⟨hw,T,hT,h₁,h₂,h₃⟩ := quantitative_linear_rouche hR hr'.le ha hhol hD (h₀.trans_lt hh)
  exact ⟨hr',hhol,hD,hw,T,hT,h₁,h₂,h₃⟩

end
end LinIsing.UISDC.Negative
