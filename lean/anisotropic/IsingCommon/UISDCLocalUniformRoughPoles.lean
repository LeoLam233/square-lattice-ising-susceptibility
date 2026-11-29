import IsingCommon.UISDCLocalUniformRoughScalar
import IsingCommon.UISDCLocalRoughPoleSize
import IsingCommon.UISDCLocalRoughDivision

/-! Real loss barycenter and the original two Rouché circles with a
common disk, positive slope margin, and variance constant. All constants
precede the admissible parameter, the dimension and the angular array. -/
namespace LinIsing.UISDC.Negative
noncomputable section
open Set Filter Complex Metric
open scoped Topology BigOperators Interval

theorem uniform_rough_loss_pole {s : ℕ} {F : Family s} (hF : Admissible F) :
    ∃ r>0,∃ σ>0,∃ C>0,∃ c>0,∀ η∈parameterSet F,∀ n : ℕ,0<n → ∀ q : Fin n→ℝ,
      let S := ∑ i,q i^2
      let m := meanLoss q
      let G := fun z : ℂ => edgeGamma (phase F) (fun t => F.chart t η) z (fun i => (q i:ℂ))
      let f := smallAngleField F η q
      S<σ → AnalyticOnNhd ℂ f (closedBall (m:ℂ) r) ∧
      (∮ z in C((m:ℂ),r),deriv f z/f z)=2*(Real.pi:ℂ)*I ∧
      ∃ T∈ball (m:ℂ) r,G T=(n:ℂ)*((phase F:ℂ)*I) ∧ 
        ‖T-(m:ℂ)‖≤C*displacementSquare n (centeredLoss q)/(n:ℝ) ∧
        c*(n:ℝ)≤‖deriv G T‖ ∧ ∀ z∈closedBall (m:ℂ) r,G z=(n:ℂ)*((phase F:ℂ)*I) → z=T := by
  obtain ⟨R,hR,M,hM,a₀,ha₀,H⟩ := physical_uniform_rough_scalar hF
  let r := R/4
  have hr : 0<r := by dsimp [r];positivity
  let σ := min 1 (min r (a₀*r/(4*M)))
  have hσ : 0<σ := lt_min zero_lt_one (lt_min hr (by positivity))
  let C := 2*M/a₀
  have hC : 0<C := by dsimp only [C];positivity
  refine ⟨r,hr,σ,hσ,C,hC,a₀/2,half_pos ha₀,?_⟩
  intro η hη
  let g := roughScalar F η
  let a := fderiv ℂ g (0,0) (1,0)
  obtain ⟨hla,_,hA,_,hquad⟩ := H η hη
  change a₀≤‖a‖ at hla
  have ha' : 0<‖a‖ := ha₀.trans_le hla
  have ha := norm_pos_iff.mp ha' 
  intro n hn q
  let N : ℝ := n
  let S := ∑ i,q i^2
  let m := meanLoss q
  let v := centeredLoss q
  let V := displacementSquare n v
  let f := smallAngleField F η q
  let G := fun z : ℂ => edgeGamma (phase F) (fun t => F.chart t η) z (fun i => (q i:ℂ))
  have hN : 1≤N := by dsimp only [N];exact_mod_cast hn
  have hn' : 0<N := zero_lt_one.trans_le hN
  have hS : 0≤S := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hV : 0≤V := displacementSquare_nonneg n v
  obtain ⟨hv,hm,hmS,_,hvar,hmax⟩ := loss_moment_bounds hn q
  dsimp only
  intro hcut
  have hsmall : S<1 := hcut.trans_le (min_le_left _ _)
  have hrS : S<r := hcut.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hS₀' : S<a₀*r/(4*M) := hcut.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hS' : S<‖a‖*r/(4*M) := hS₀'.trans_le (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hla hr.le) (by positivity))
  have hVS : V≤S := hvar.trans (by nlinarith only [mul_nonneg hS (sub_nonneg.mpr hsmall.le),hS])
  have hm' : m<r := (hmS.trans (div_le_self hS (by dsimp [N] at hN;linarith : 1≤2*(n:ℝ)))).trans_lt hrS
  have hmnorm : ‖(m:ℂ)‖=m := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hm]
  have hbox (z : ℂ) (hz : z∈closedBall (m:ℂ) r) (i : Fin n) :
      (z,(m:ℂ)+v i)∈ball ((0:ℂ),(0:ℂ)) R := by
    rw [mem_ball,Prod.dist_eq,max_lt_iff,dist_zero_right,dist_zero_right]
    have htri : ‖z‖≤‖z-(m:ℂ)‖+‖(m:ℂ)‖ := by simpa using norm_add_le (z-(m:ℂ)) (m:ℂ)
    rw [hmnorm] at htri
    have hz' := mem_closedBall_iff_norm.mp hz
    have he : (m:ℂ)+v i=(angleLoss (q i):ℂ) := by dsimp [m,v,centeredLoss];push_cast;ring
    rw [he,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (angle_loss_bounds _).1]
    dsimp only [r] at hrS hm' hz'
    exact ⟨by linarith,by linarith only [hrS,hmax i,hS,hR]⟩
  have hbase : ((m:ℂ),(m:ℂ))∈ball ((0:ℂ),(0:ℂ)) R := by
    rw [mem_ball,Prod.dist_eq,max_self,dist_zero_right,hmnorm]
    dsimp only [r] at hm'
    linarith
  have hhol : AnalyticOnNhd ℂ f (closedBall (m:ℂ) r) := by
    intro z hz
    apply AnalyticAt.div_const
    exact Finset.analyticAt_fun_sum Finset.univ (fun i _ => ((hA _ (hbox z hz i)).1.comp_of_eq (f:=fun t : ℂ => (t,(m:ℂ)+v i)) (analyticAt_id.prod analyticAt_const) rfl).sub analyticAt_const)
  have hb (z : ℂ) (hz : z∈closedBall (m:ℂ) r) : ‖deriv f z-a‖≤‖a‖/2 :=
    centeredPhaseAverage_deriv_close n g _ (m:ℂ) a v z hn (fun i => (hA _ (hbox z hz i)).1.differentiableAt) (fun i => (hA _ (hbox z hz i)).2)
  have he : ‖f (m:ℂ)‖≤M*V/N := centeredPhaseAverage_quadratic_bound n g _ (m:ℂ) (m:ℂ) v M (rough_scalar_diagonal hF η _) hv
    (fun i => hquad _ hbase _ (hbox (m:ℂ) (mem_closedBall_self hr.le) i))
  have hsa := (lt_div_iff₀ (by positivity : 0<4*M)).mp hS'
  have hcenter : ‖f (m:ℂ)‖<‖a‖*r/2 := he.trans_lt ((div_le_self (mul_nonneg hM.le hV) hN).trans_lt (by
    nlinarith only [hsa,mul_le_mul_of_nonneg_left hVS hM.le,mul_pos ha' hr]))
  obtain ⟨hw,T,hT,hz,hD,hshift,huniq⟩ := rouche_zero_location hr ha hhol hb hcenter
  have hG : G=(fun z => (n:ℂ)*f z+(n:ℂ)*((phase F:ℂ)*I)) := small_angle_gamma F η q hn
  have hN₀ : (n:ℂ)≠0 := by exact_mod_cast hn.ne'
  have hiff (z : ℂ) : G z=(n:ℂ)*((phase F:ℂ)*I) ↔ f z=0 := by rw [hG];simp [hN₀]
  have hder : deriv G T=(n:ℂ)*deriv f T := by
    rw [hG]
    exact (((hhol _ (ball_subset_closedBall hT)).differentiableAt.hasDerivAt.const_mul _).add_const _).deriv
  have hb' := hb T (ball_subset_closedBall hT)
  have hnorm : ‖a‖≤‖deriv f T-a‖+‖deriv f T‖ := by
    have hh := norm_sub_le (deriv f T) (deriv f T-a)
    simpa only [sub_sub_cancel,norm_sub_rev (deriv f T) a,add_comm] using hh
  refine ⟨hhol,hw,T,hT,(hiff T).mpr hz,hshift.trans ?_,?_,fun z hzr hh => huniq z hzr ((hiff z).mp hh)⟩
  · apply (div_le_iff₀ ha').mpr
    calc 2*‖f (m:ℂ)‖≤2*(M*V/N) := by linarith only [he]
         _=C*V/N*a₀ := by dsimp only [C];field_simp
         _≤C*V/N*‖a‖ := mul_le_mul_of_nonneg_left hla (by positivity)
  · rw [hder,norm_mul,Complex.norm_natCast]
    exact (mul_le_mul_of_nonneg_right (by linarith only [hnorm,hb',hla] : a₀/2≤‖deriv f T‖) hn'.le).trans_eq (mul_comm ..)

theorem uniform_rough_field_tube {s : ℕ} {F : Family s} (hF : Admissible F) :
    ∃ r>0,∃ σ>0,∃ C>0,∃ c>0,∀ η∈parameterSet F,
    let a := fderiv ℂ (roughScalar F η) (0,0) (1,0)
    c≤‖a‖ ∧ ∀ n : ℕ,0<n → ∀ q : Fin n→ℝ,
      let S := ∑ i,q i^2
      let f := smallAngleField F η q
      S<σ → AnalyticOnNhd ℂ f (closedBall (0:ℂ) r) ∧
        (∀ z∈closedBall (0:ℂ) r,‖deriv f z-a‖≤‖a‖/2) ∧ ‖f 0‖≤C*S/(n:ℝ) := by
  obtain ⟨R,hR,M,hM,a₀,ha₀,H⟩ := physical_uniform_rough_scalar hF
  let r := R/2
  let σ := min R 1
  let C := 2*M+1
  have hC : 0<C := by dsimp only [C];linarith
  refine ⟨r,half_pos hR,σ,lt_min hR zero_lt_one,C,hC,a₀,ha₀,?_⟩
  intro η hη
  let g := roughScalar F η
  let a := fderiv ℂ g (0,0) (1,0)
  let D := fderiv ℂ g (0,0)
  obtain ⟨hla,hDb,hA,_,hquad⟩ := H η hη
  change ‖D‖≤M at hDb
  refine ⟨hla,?_⟩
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
    rw [sub_zero,hXnorm] at hq
    have hcenter : g (0:Prod ℂ ℂ)=(phase F:ℂ)*I := rough_scalar_diagonal hF η 0
    change ‖g X-g 0-D X‖≤M*ξ i^2 at hq
    rw [hcenter] at hq
    rw [hXnorm] at hf
    rw [he]
    have hh : ‖g X-(phase F:ℂ)*I‖≤‖g X-(phase F:ℂ)*I-D X‖+‖D X‖ := by simpa only [sub_add_cancel] using norm_add_le (g X-(phase F:ℂ)*I-D X) (D X)
    exact hh.trans (by dsimp only [C];nlinarith only [hf,hq,mul_le_mul_of_nonneg_left hsq hM.le,mul_le_mul_of_nonneg_right hDb (hx i),hx i])
  have hsum' := (norm_sum_le Finset.univ (fun i => g (0,(m:ℂ)+v i)-(phase F:ℂ)*I)).trans (Finset.sum_le_sum (fun i _ => hpt i))
  rw [←Finset.mul_sum] at hsum'
  change ‖(∑ i,(g (0,(m:ℂ)+v i)-(phase F:ℂ)*I))/(n:ℂ)‖≤C*S/(n:ℝ)
  rw [norm_div,Complex.norm_natCast]
  exact div_le_div_of_nonneg_right (hsum'.trans (mul_le_mul_of_nonneg_left (hsum.trans (by linarith only [hs₀])) hC.le)) (Nat.cast_nonneg n)

theorem uniform_rough_rouche_circle {s : ℕ} {F : Family s} (hF : Admissible F) :
    ∃ r>0,∃ σ>0,∃ K>0,∃ c>0,∀ η∈parameterSet F,
    let a := fderiv ℂ (roughScalar F η) (0,0) (1,0)
    c≤‖a‖ ∧ ∀ n : ℕ,0<n → ∀ q : Fin n→ℝ,
      let S := ∑ i,q i^2
      let f := smallAngleField F η q
      let R := K*S/(n:ℝ)
      0<S → S<σ → R<r ∧ AnalyticOnNhd ℂ f (closedBall 0 r) ∧
        (∀ z∈closedBall 0 r,‖deriv f z-a‖≤‖a‖/2) ∧
        (∮ z in C(0,R),deriv f z/f z)=2*(Real.pi:ℂ)*I ∧
        ∃ T∈ball (0:ℂ) R,f T=0 ∧ deriv f T≠0 ∧ ∀ z∈closedBall 0 r,f z=0 → z=T := by
  obtain ⟨r,hr,σ,hσ,C,hC,a₀,ha₀,H⟩ := uniform_rough_field_tube hF
  let K := 4*C/a₀
  have hK : 0<K := by dsimp only [K];positivity
  refine ⟨r,hr,min σ (r/K),lt_min hσ (div_pos hr hK),K,hK,a₀,ha₀,?_⟩
  intro η hη
  let a := fderiv ℂ (roughScalar F η) (0,0) (1,0)
  obtain ⟨hla,h⟩ := H η hη
  change a₀≤‖a‖ at hla
  have ha := norm_pos_iff.mp (ha₀.trans_le hla)
  refine ⟨hla,?_⟩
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
    have he : a₀*R/2=2*(C*S/(n:ℝ)) := by dsimp only [R,K];field_simp;ring
    have low : a₀*R/2≤‖a‖*R/2 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hla hR.le) (by norm_num)
    rw [he] at low
    linarith only [div_pos (mul_pos hC hS) hp,low]
  obtain ⟨hw,T,hT,h₁,h₂,h₃⟩ := quantitative_linear_rouche hR hr'.le ha hhol hD (h₀.trans_lt hh)
  exact ⟨hr',hhol,hD,hw,T,hT,h₁,h₂,h₃⟩

theorem uniform_physical_rough_pole_size {s : ℕ} {F : Family s} (hF : Admissible F) :
    ∃ r>0,∃ σ₀>0,∃ K>0,∃ c>0,∀ η∈parameterSet F,∀ σ : ℝ,σ≤σ₀ → ∀ n : ℕ,0<n → ∀ q : Fin n→ℝ,
      let S := ∑ i,q i^2
      let G := fun z : ℂ => edgeGamma (phase F) (fun t => F.chart t η) z (fun i => (q i:ℂ))
      S<σ → ∃ T∈ball (meanLoss q:ℂ) r,G T=(n:ℂ)*((phase F:ℂ)*I) ∧
        (1-K*σ)*S/(2*(n:ℝ))≤‖T‖ ∧ ‖T‖≤K*S/(n:ℝ) ∧
        c*(n:ℝ)≤‖deriv G T‖ ∧ (0<S → T≠0) ∧
        ∀ z∈closedBall (meanLoss q:ℂ) r,G z=(n:ℂ)*((phase F:ℂ)*I) → z=T := by
  obtain ⟨r,hr,a,ha,C,hC,c,hc,h⟩ := uniform_rough_loss_pole hF
  let K := 1+C
  have hK : 0<K := by dsimp [K];linarith
  let σ₀ := min 1 (min a (1/(2*K)))
  have hσ₀ : 0<σ₀ := lt_min zero_lt_one (lt_min ha (by positivity))
  refine ⟨r,hr,σ₀,hσ₀,K,hK,c,hc,?_⟩
  intro η hη σ hσ n hn q
  let S := ∑ i,q i^2
  dsimp only
  intro hs
  have hmin := hσ.trans (min_le_right 1 (min a (1/(2*K))))
  obtain ⟨_,_,T,hT,he,hshift,hder,huniq⟩ := h η hη n hn q (hs.trans_le (hmin.trans (min_le_left _ _)))
  obtain ⟨_,hm,hu,hl,hvar,_⟩ := loss_moment_bounds hn q
  have hN : 0<(n:ℝ) := by exact_mod_cast hn
  have hs₀ : 0≤S := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have h := rough_root_size hN hs₀ hs.le (hσ.trans (min_le_left _ _)) hC hm hu hl
    (hshift.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hvar hC.le) hN.le))
  refine ⟨T,hT,he,h.1,h.2,hder,?_,huniq⟩
  intro hpos
  have hb := (le_div_iff₀ (by positivity : 0<2*K)).mp (hmin.trans (min_le_right _ _))
  exact norm_pos_iff.mp ((div_pos (mul_pos (by linarith only [hb,mul_comm σ K] : 0<1-K*σ) hpos) (by positivity)).trans_le h.1)

end
end LinIsing.UISDC.Negative
