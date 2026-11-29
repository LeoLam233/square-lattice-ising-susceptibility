import IsingCommon.UISDCLocalRoughDispersion
import IsingCommon.UISDCLocalRoucheLocation

/-! On all small angular configurations, with no winding restriction,
the empirical average of ξ yields the paper's quadratic-variance
correction. This is the same physical angular dispersion at every
label, with the genuine derivative in temperature. -/
namespace LinIsing.UISDC.Negative
noncomputable section
open Set Filter Complex Metric
open scoped Topology BigOperators Interval

def smallAngleField {s n : ℕ} (F : Family s) (η : Fin s→ℂ) (q : Fin n→ℝ) :=
  centeredPhaseAverage n (roughScalar F η) ((phase F:ℂ)*I) (meanLoss q:ℂ) (centeredLoss q)

theorem scalar_fill_rough {s n : ℕ} (F : Family s) (η : Fin s→ℂ) (q : Fin n→ℝ) (z : ℂ) (i : Fin n) :
    roughScalar F η (z,(meanLoss q:ℂ)+centeredLoss q i)=physicalScalar F η (z,(q i:ℂ)) := by
  rw [show (meanLoss q:ℂ)+centeredLoss q i=(angleLoss (q i):ℂ) by unfold centeredLoss;push_cast;ring]
  exact rough_spectral_value F η z (q i)

theorem small_angle_gamma {s n : ℕ} (F : Family s) (η : Fin s→ℂ) (q : Fin n→ℝ) (hn : 0<n) :
    (fun z : ℂ => edgeGamma (phase F) (fun t => F.chart t η) z (fun i => (q i:ℂ)))=
      fun z => (n:ℂ)*smallAngleField F η q z+(n:ℂ)*((phase F:ℂ)*I) := by
  funext z
  unfold smallAngleField centeredPhaseAverage
  rw [show (n:ℂ)*((∑ i,(_ : ℂ))/(n:ℂ))=(∑ i,_) by exact mul_div_cancel₀ _ (by exact_mod_cast hn.ne')]
  simp only [scalar_fill_rough,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,sub_add_cancel]
  rfl

theorem rough_loss_pole {s : ℕ} {F : Family s} (hF : Admissible F) {η : Fin s→ℂ} (hη : η∈parameterSet F) :
    ∃ r>0,∃ σ>0,∃ C>0,∃ c>0,∀ n : ℕ,0<n → ∀ q : Fin n→ℝ,
      let S := ∑ i,q i^2
      let m := meanLoss q
      let G := fun z : ℂ => edgeGamma (phase F) (fun t => F.chart t η) z (fun i => (q i:ℂ))
      let f := smallAngleField F η q
      S<σ → AnalyticOnNhd ℂ f (closedBall (m:ℂ) r) ∧
      (∮ z in C((m:ℂ),r),deriv f z/f z)=2*(Real.pi:ℂ)*I ∧
      ∃ T∈ball (m:ℂ) r,G T=(n:ℂ)*((phase F:ℂ)*I) ∧ 
        ‖T-(m:ℂ)‖≤C*displacementSquare n (centeredLoss q)/(n:ℝ) ∧
        c*(n:ℝ)≤‖deriv G T‖ ∧ ∀ z∈closedBall (m:ℂ) r,G z=(n:ℂ)*((phase F:ℂ)*I) → z=T := by
  let g := roughScalar F η
  let a := fderiv ℂ g (0,0) (1,0)
  have ha : a≠0 := by
    dsimp only [a,g]
    rw [(rough_scalar_origin hF hη).2]
    exact physical_origin_slope_ne hF hη
  have ha' := norm_pos_iff.mpr ha
  obtain ⟨R,M,hR,hM,hA,_,hquad⟩ := analytic_phase_uniform_estimates (rough_scalar_origin hF hη).1 ha
  let r := R/4
  have hr : 0<r := by dsimp [r];positivity
  let σ := min 1 (min r (‖a‖*r/(4*M)))
  have hσ : 0<σ := lt_min zero_lt_one (lt_min hr (by positivity))
  let C := 2*M/‖a‖
  have hC : 0<C := by dsimp [C];positivity
  refine ⟨r,hr,σ,hσ,C,hC,‖a‖/2,by positivity,?_⟩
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
  have hS' : S<‖a‖*r/(4*M) := hcut.trans_le ((min_le_right _ _).trans (min_le_right _ _))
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
         _=C*V/N*‖a‖ := by dsimp only [C];field_simp
  · rw [hder,norm_mul,Complex.norm_natCast]
    exact (mul_le_mul_of_nonneg_right (by linarith only [hnorm,hb'] : ‖a‖/2≤‖deriv f T‖) hn'.le).trans_eq (mul_comm ..)

end
end LinIsing.UISDC.Negative
