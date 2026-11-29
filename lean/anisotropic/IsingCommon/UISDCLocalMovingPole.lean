import IsingCommon.UISDCLocalScalarGerm
import IsingCommon.UISDCLocalRoucheLocation

/-! Rouché's theorem for the original first-winding averaged equation
on a single disk independent of the particle number and shape. -/
namespace LinIsing.UISDC.Negative
noncomputable section
open Set Filter Complex Metric
open scoped Topology Interval BigOperators

def windingCenter (n : ℕ) : ℂ := ((Real.pi/(n:ℝ):ℝ):ℂ)
def windingField {s n : ℕ} (F : Family s) (η : Fin s→ℂ) (v : Fin n→ℂ) :=
  centeredPhaseAverage n (physicalScalar F η) ((phase F:ℂ)*I) (windingCenter n) v

theorem windingField_zero_iff {s n : ℕ} (F : Family s) (η : Fin s→ℂ) (v : Fin n→ℂ) (t : ℂ) (hn : 0<n) :
    windingField F η v t=0 ↔ edgeGamma (phase F) (fun z => F.chart z η) t (fun i => windingCenter n+v i)=(n:ℂ)*((phase F:ℂ)*I) := by
  have hn' : (n:ℂ)≠0 := by exact_mod_cast hn.ne'
  simp only [windingField,centeredPhaseAverage,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,div_eq_zero_iff,hn',or_false,sub_eq_zero,edgeGamma,physicalScalar]

theorem physical_moving_pole {s : ℕ} {F : Family s} (hF : Admissible F) {η : Fin s→ℂ} (hη : η∈parameterSet F) :
    ∃ r>0, ∃ σ>0, ∃ C>0, ∀ᶠ n : ℕ in atTop,∀ v : Fin n→ℂ,
      (∑ i,v i)=0 → displacementSquare n v<σ →
      (∮ z in C((tau n:ℂ),r),deriv (windingField F η v) z/windingField F η v z)=2*(Real.pi:ℂ)*I ∧
      ∃ T∈ball (tau n:ℂ) r,
        edgeGamma (phase F) (fun z => F.chart z η) T (fun i => windingCenter n+v i)=(n:ℂ)*((phase F:ℂ)*I) ∧
        deriv (windingField F η v) T≠0 ∧ ‖T-(tau n:ℂ)‖≤C*displacementSquare n v/(n:ℝ) ∧
        ∀ z∈closedBall (tau n:ℂ) r,
          edgeGamma (phase F) (fun z => F.chart z η) z (fun i => windingCenter n+v i)=(n:ℂ)*((phase F:ℂ)*I) → z=T := by
  let g := physicalScalar F η
  let a := fderiv ℂ g (0,0) (1,0)
  have ha : a≠0 := physical_origin_slope_ne hF hη
  have ha' := norm_pos_iff.mpr ha
  obtain ⟨R,M,hR,hM,hA,_,hquad⟩ := analytic_phase_uniform_estimates (physical_scalar_origin hF hη).1 ha
  let r := R/4
  have hr : 0<r := by dsimp [r];positivity
  let σ := min (r^2) (‖a‖*r/(4*M))
  have hσ : 0<σ := lt_min (sq_pos_of_pos hr) (by positivity)
  let C := 2*M/‖a‖
  have hC : 0<C := by dsimp [C];positivity
  refine ⟨r,hr,σ,hσ,C,hC,?_⟩
  have ht := IsingBulk.Anisotropic.NegativeDominance.tau_complex_tendsto_zero.eventually (ball_mem_nhds (0:ℂ) hr)
  have hd := IsingBulk.Anisotropic.NegativeDominance.winding_angle_complex_tendsto_zero.eventually (ball_mem_nhds (0:ℂ) hr)
  filter_upwards [ht,hd,eventually_ge_atTop (1:ℕ)] with n hτ hd hn
  intro v hv hQ
  let t : ℂ := tau n
  let q := windingCenter n
  let Q := displacementSquare n v
  have hq : ‖q‖<r := mem_ball_zero_iff.mp hd
  have ht' : ‖t‖<r := mem_ball_zero_iff.mp hτ
  have Q₀ : 0≤Q := displacementSquare_nonneg n v
  have hnR : 1≤(n:ℝ) := by exact_mod_cast hn
  have hnr : 0<(n:ℝ) := by linarith
  have hself : (t,q)∈ball ((0:ℂ),(0:ℂ)) R := by
    rw [mem_ball,Prod.dist_eq,max_lt_iff,dist_zero_right,dist_zero_right]
    dsimp [r] at ht' hq
    exact ⟨by linarith,by linarith⟩
  have hentry (i : Fin n) : ‖v i‖<r := by
    have hq' : ‖v i‖^2≤Q := Finset.single_le_sum (fun j (_:j∈Finset.univ) => sq_nonneg ‖v j‖) (Finset.mem_univ i)
    have hQR : Q<r^2 := hQ.trans_le (min_le_left _ _)
    nlinarith only [hq',hQR,hr,(norm_nonneg (v i))]
  have hbox (z : ℂ) (hz : z∈closedBall t r) (i : Fin n) : (z,q+v i)∈ball ((0:ℂ),(0:ℂ)) R := by
    rw [mem_ball,Prod.dist_eq,max_lt_iff,dist_zero_right,dist_zero_right]
    have hz' := mem_closedBall_iff_norm.mp hz
    have h₁ : ‖z‖≤‖z-t‖+‖t‖ := by simpa using norm_add_le (z-t) t
    have h₂ := norm_add_le q (v i)
    have hv' := hentry i
    dsimp [r] at ht' hq hz' hv'
    exact ⟨by linarith,by linarith⟩
  let f := windingField F η v
  have hhol : AnalyticOnNhd ℂ f (closedBall t r) := by
    intro z hz
    have hh (i : Fin n) : AnalyticAt ℂ (fun z : ℂ => g (z,q+v i)-((phase F:ℂ)*I)) z :=
      ((hA _ (hbox z hz i)).1.comp_of_eq (f:=fun w : ℂ => (w,q+v i)) (analyticAt_id.prod analyticAt_const) rfl).sub analyticAt_const
    exact (Finset.analyticAt_fun_sum Finset.univ (fun i _ => hh i)).div_const
  have hb (z : ℂ) (hz : z∈closedBall t r) : ‖deriv f z-a‖≤‖a‖/2 :=
    centeredPhaseAverage_deriv_close n g _ q a v z hn (fun i => (hA _ (hbox z hz i)).1.differentiableAt)
      (fun i => (hA _ (hbox z hz i)).2)
  have hzero : ‖f t‖≤ M*Q/(n:ℝ) :=
    centeredPhaseAverage_quadratic_bound n g _ q t v M (physical_scalar_center hF η n) hv
      (fun i => hquad _ hself _ (hbox t (mem_closedBall_self hr.le) i))
  have hleft : M*Q<‖a‖*r/4 := by
    have hv' : Q<‖a‖*r/(4*M) := hQ.trans_le (min_le_right _ _)
    have h := (lt_div_iff₀ (by positivity : 0<4*M)).mp hv'
    linarith
  have hc : ‖f t‖<‖a‖*r/2 :=
    hzero.trans_lt ((div_le_self (mul_nonneg hM.le Q₀) hnR).trans_lt (by linarith [mul_pos ha' hr]))
  obtain ⟨hw,T,hT,h0,hD,hpos,hu⟩ := rouche_zero_location hr ha hhol hb hc
  refine ⟨hw,T,hT,(windingField_zero_iff F η v T hn).mp h0,hD,?_,fun z hz he => hu z hz ((windingField_zero_iff F η v z hn).mpr he)⟩
  apply hpos.trans
  apply (div_le_iff₀ ha').mpr
  calc 2*‖f t‖≤2*(M*Q/(n:ℝ)) := by linarith
       _=C*Q/(n:ℝ)*‖a‖ := by dsimp [C];field_simp [ha'.ne']

end
end LinIsing.UISDC.Negative
