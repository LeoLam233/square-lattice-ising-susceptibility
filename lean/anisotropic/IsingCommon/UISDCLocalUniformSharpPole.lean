import IsingCommon.UISDCLocalUniformSharpScalar
import IsingCommon.UISDCLocalHolomorphicPole

/-! For the same temperature/angle disks and shape ball, every parameter in
 the physical family has the unique holomorphic moving first-winding zero. -/
namespace LinIsing.UISDC.Negative
noncomputable section
open Set Filter Complex Metric
open scoped Topology Interval BigOperators

theorem common_moving_pole {s : ℕ} {F : Family s} (hF : Admissible F) :
    ∃ r>0, ∃ σ>0, ∃ C>0, ∀ᶠ n : ℕ in atTop,∀ η∈parameterSet F,∀ v : Fin n→ℂ,
      (∑ i,v i)=0 → displacementSquare n v<σ →
      (∮ z in C((tau n:ℂ),r),deriv (windingField F η v) z/windingField F η v z)=2*(Real.pi:ℂ)*I ∧
      ∃ T∈ball (tau n:ℂ) r,
        edgeGamma (phase F) (fun z => F.chart z η) T (fun i => windingCenter n+v i)=(n:ℂ)*((phase F:ℂ)*I) ∧
        deriv (windingField F η v) T≠0 ∧ ‖T-(tau n:ℂ)‖≤C*displacementSquare n v/(n:ℝ) ∧
        ∀ z∈closedBall (tau n:ℂ) r,
          edgeGamma (phase F) (fun z => F.chart z η) z (fun i => windingCenter n+v i)=(n:ℂ)*((phase F:ℂ)*I) → z=T := by
  obtain ⟨R,hR,M,hM,m,hm,H⟩ := common_phase_scalar_estimates (physicalScalar F) (scalar_family_angular_box hF)
  let r := R/4
  have hr : 0<r := by dsimp [r];positivity
  let σ := min (r^2) (m*r/(4*M))
  have hσ : 0<σ := lt_min (sq_pos_of_pos hr) (by positivity)
  let C := 2*M/m
  have hC : 0<C := by dsimp [C];positivity
  refine ⟨r,hr,σ,hσ,C,hC,?_⟩
  have ht := IsingBulk.Anisotropic.NegativeDominance.tau_complex_tendsto_zero.eventually (ball_mem_nhds (0:ℂ) hr)
  have hd := IsingBulk.Anisotropic.NegativeDominance.winding_angle_complex_tendsto_zero.eventually (ball_mem_nhds (0:ℂ) hr)
  filter_upwards [ht,hd,eventually_ge_atTop (1:ℕ)] with n hτ hd hn
  intro η hη v hv hQ
  let g := physicalScalar F η
  let a := fderiv ℂ g (0,0) (1,0)
  obtain ⟨hslope,_,hA,_,hquad⟩ := H η hη
  have ha' : 0<‖a‖ := hm.trans_le hslope
  have ha : a≠0 := norm_pos_iff.mp ha' 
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
    have hv' : Q<m*r/(4*M) := hQ.trans_le (min_le_right _ _)
    have h := (lt_div_iff₀ (by positivity : 0<4*M)).mp hv'
    linarith only [h,mul_le_mul_of_nonneg_right hslope hr.le]
  have hc : ‖f t‖<‖a‖*r/2 :=
    hzero.trans_lt ((div_le_self (mul_nonneg hM.le Q₀) hnR).trans_lt (by linarith [mul_pos ha' hr]))
  obtain ⟨hw,T,hT,h0,hD,hpos,hu⟩ := rouche_zero_location hr ha hhol hb hc
  refine ⟨hw,T,hT,(windingField_zero_iff F η v T hn).mp h0,hD,?_,fun z hz he => hu z hz ((windingField_zero_iff F η v z hn).mpr he)⟩
  apply hpos.trans
  apply (div_le_iff₀ ha').mpr
  calc 2*‖f t‖≤2*(M*Q/(n:ℝ)) := by linarith
       _=C*Q/(n:ℝ)*m := by dsimp only [C];field_simp [hm.ne']
       _≤C*Q/(n:ℝ)*‖a‖ := mul_le_mul_of_nonneg_left hslope (div_nonneg (mul_nonneg hC.le Q₀) hnr.le)


set_option maxHeartbeats 550000 in
theorem common_holomorphic_pole {s : ℕ} {F : Family s} (hF : Admissible F) :
    ∃ r>0, ∃ σ>0, ∃ C>0, ∀ᶠ n : ℕ in atTop,∀ η∈parameterSet F,∃ T : complexPlane n→ℂ,
      AnalyticOnNhd ℂ T (shapeBall n σ) ∧ ∀ v∈shapeBall n σ,
        T v∈ball (tau n:ℂ) r ∧
        edgeGamma (phase F) (fun z => F.chart z η) (T v) (fun i => windingCenter n+(v:Fin n→ℂ) i)=(n:ℂ)*((phase F:ℂ)*I) ∧
        deriv (windingField F η (v:Fin n→ℂ)) (T v)≠0 ∧ ‖T v-(tau n:ℂ)‖≤C*displacementSquare n v/(n:ℝ) ∧
        ∀ z∈closedBall (tau n:ℂ) r,windingField F η (v:Fin n→ℂ) z=0 → z=T v := by
  classical
  obtain ⟨r,hr,S,hS,C,hC,h⟩ := common_moving_pole hF
  obtain ⟨D,hD,_,_,_,_,hbox⟩ := scalar_family_angular_box hF
  let σ := min S (min ((D/4)^2) (D/(4*C)))
  have hσ : 0<σ := lt_min hS (lt_min (by positivity) (by positivity))
  refine ⟨r,hr,σ,hσ,C,hC,?_⟩
  have ht := IsingBulk.Anisotropic.NegativeDominance.tau_complex_tendsto_zero.eventually (ball_mem_nhds (0:ℂ) (show 0<D/4 by positivity))
  have hd := IsingBulk.Anisotropic.NegativeDominance.winding_angle_complex_tendsto_zero.eventually (ball_mem_nhds (0:ℂ) (show 0<D/4 by positivity))
  filter_upwards [h,ht,hd,eventually_ge_atTop (1:ℕ)] with n Hn ht hd hn'
  intro η hη
  have hn := Hn η hη
  have hA {p : ℂ × ℂ} (hp : dist p (0,0)<D) := (hbox η hη).1 p hp
  let _ : CompleteSpace (complexPlane n) := FiniteDimensional.complete ℂ _
  have hex (v : complexPlane n) (hv : v∈shapeBall n σ) := (hn v v.property ((show displacementSquare n v<σ from hv).trans_le (min_le_left _ _))).2
  let T := fun v : complexPlane n => if hv : v∈shapeBall n σ then (hex v hv).choose else (tau n:ℂ)
  have hT (v : complexPlane n) (hv : v∈shapeBall n σ) := (hex v hv).choose_spec
  have hT' (v : complexPlane n) (hv : v∈shapeBall n σ) : T v=(hex v hv).choose := dite_eq_left hv
  have htau : ‖(tau n:ℂ)‖<D/4 := mem_ball_zero_iff.mp ht
  have hq : ‖windingCenter n‖<D/4 := mem_ball_zero_iff.mp hd
  have hnr : 1≤(n:ℝ) := by exact_mod_cast hn'
  have hTball (v : complexPlane n) (hv : v∈shapeBall n σ) (i : Fin n) :
      dist (T v,windingCenter n+(v:Fin n→ℂ) i) ((0:ℂ),(0:ℂ))<D := by
    let Q := displacementSquare n v
    have hQ : Q<σ := hv
    have hb := (hT v hv).2.2.2.1
    rw [←hT' v hv] at hb
    have hcσ := hQ.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have hsσ := hQ.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hi : ‖(v:Fin n→ℂ) i‖^2≤Q := Finset.single_le_sum (fun j (_:j∈Finset.univ) => sq_nonneg ‖(v:Fin n→ℂ) j‖) (Finset.mem_univ i)
    have hsi : ‖(v:Fin n→ℂ) i‖<D/4 := by nlinarith only [hsσ,hi,hD,norm_nonneg ((v:Fin n→ℂ) i)]
    have hu := hb.trans (div_le_self (mul_nonneg hC.le (displacementSquare_nonneg n v)) hnr)
    have hcm := (lt_div_iff₀ (by positivity : 0<4*C)).mp hcσ
    have hsum : ‖T v‖≤‖T v-(tau n:ℂ)‖+‖(tau n:ℂ)‖ := by simpa using norm_add_le (T v-(tau n:ℂ)) (tau n:ℂ)
    rw [Prod.dist_eq,max_lt_iff,dist_zero_right,dist_zero_right]
    refine ⟨?_,(norm_add_le _ _).trans_lt (by linarith)⟩
    dsimp [Q] at hcm
    linarith
  let Φ := fun p : complexPlane n × ℂ => windingField F η (p.1:Fin n→ℂ) p.2
  have hU := shapeBall_open n σ
  refine ⟨T,?_,?_⟩
  · intro v hv
    have ha (i : Fin n) : AnalyticAt ℂ (fun p : complexPlane n × ℂ => (p.2,windingCenter n+(p.1:Fin n→ℂ) i)) (v,T v) := by
      have he : AnalyticAt ℂ (fun p : complexPlane n × ℂ => (p.1:Fin n→ℂ) i) (v,T v) :=
        (((ContinuousLinearMap.proj i : (Fin n→ℂ)→L[ℂ]ℂ).comp (complexPlane n).subtypeL).comp (ContinuousLinearMap.fst ℂ (complexPlane n) ℂ)).analyticAt (v,T v)
      exact analyticAt_snd.prod (analyticAt_const.add he)
    have hΦ : AnalyticAt ℂ Φ (v,T v) := by
      have hh (i : Fin n) := ((hA (hTball v hv i)).fun_comp_of_eq (f:=fun p : complexPlane n × ℂ => (p.2,windingCenter n+(p.1:Fin n→ℂ) i)) (ha i) rfl).sub (analyticAt_const (v:=((phase F:ℂ)*I)))
      exact (Finset.analyticAt_fun_sum Finset.univ (fun i _ => hh i)).div_const
    have hTv := hT v hv
    rw [←hT' v hv] at hTv
    have hD' : deriv (fun z : ℂ => Φ (v,z)) (T v)≠0 := by
      change deriv (windingField F η (v:Fin n→ℂ)) (T v)≠0
      exact hTv.2.2.1
    apply analytic_selected_root (Φ:=Φ) (T:=T) (t:=(tau n:ℂ)) (r:=r) hU _ hv hΦ hD'
    intro w hw
    have hh := hT w hw
    rw [←hT' w hw] at hh
    change T w∈ball (tau n:ℂ) r ∧ windingField F η (w:Fin n→ℂ) (T w)=0 ∧
      ∀ z∈closedBall (tau n:ℂ) r,windingField F η (w:Fin n→ℂ) z=0 → z=T w
    refine ⟨hh.1,?_,?_⟩
    · rw [windingField_zero_iff (n:=n) F η (w:Fin n→ℂ) (T w) hn']
      exact hh.2.1
    · intro z hz hew
      rw [windingField_zero_iff (n:=n) F η (w:Fin n→ℂ) z hn'] at hew
      exact hh.2.2.2.2 z hz hew
  · intro v hv
    have hh := hT v hv
    rw [←hT' v hv] at hh
    exact ⟨hh.1,hh.2.1,hh.2.2.1,hh.2.2.2.1,fun z hz he => hh.2.2.2.2 z hz ((windingField_zero_iff (n:=n) F η (v:Fin n→ℂ) z hn').mp he)⟩


end
end LinIsing.UISDC.Negative
