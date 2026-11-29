import IsingCommon.UISDCLocalMovingPole
import IsingCommon.UISDCLocalImplicitCollision

/-! The unique Rouché zero is one holomorphic function on the full common
ball in the complex zero-sum tangent space; the original actual equation,
derivative and location estimate hold for this same function. -/
namespace LinIsing.UISDC.Negative
noncomputable section
open Set Filter Complex Metric
open scoped Topology BigOperators

def complexPlane (n : ℕ) : Submodule ℂ (Fin n→ℂ) where
  carrier := {v | (∑ i,v i)=0}
  zero_mem' := by simp
  add_mem' := by intro v w hv hw;change (∑ i,(v i+w i))=0;rw [Finset.sum_add_distrib,hv,hw,add_zero]
  smul_mem' := by intro a v hv;change (∑ i,a*v i)=0;rw [←Finset.mul_sum,hv,mul_zero]

def shapeBall (n : ℕ) (σ : ℝ) : Set (complexPlane n) := {v | displacementSquare n v<σ}

theorem shapeBall_open (n : ℕ) (σ : ℝ) : IsOpen (shapeBall n σ) := by
  have h (i : Fin n) : Continuous (fun v : complexPlane n => (v:Fin n→ℂ) i) :=
    (continuous_apply i).comp continuous_subtype_val
  exact isOpen_lt (continuous_finsetSum _ (fun i _ => (h i).norm.pow 2)) continuous_const

theorem analytic_selected_root {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {Φ : E × ℂ → ℂ} {T : E→ℂ} {U : Set E} (hU : IsOpen U) {t : ℂ} {r : ℝ}
    (hroot : ∀ w∈U,T w∈ball t r ∧ Φ (w,T w)=0 ∧ ∀ z∈closedBall t r,Φ (w,z)=0 → z=T w)
    {v : E} (hv : v∈U) (hΦ : AnalyticAt ℂ Φ (v,T v))
    (hD : deriv (fun z : ℂ => Φ (v,z)) (T v)≠0) : AnalyticAt ℂ T v := by
  obtain ⟨L,hL,hLv,he⟩ := LocalPeriod.exists_analytic_scalar_root (E:=E) (F:=Φ) (v:=v) (t:=T v) hΦ (hroot v hv).2.1 hD
  apply hL.congr
  have hmem : L v∈ball t r := hLv.symm ▸ (hroot v hv).1
  have hLb := hL.continuousAt.tendsto.eventually (isOpen_ball.mem_nhds hmem)
  filter_upwards [hU.mem_nhds hv,he,hLb] with w hw hew hbw
  exact (hroot w hw).2.2 (L w) (ball_subset_closedBall hbw) hew

set_option maxHeartbeats 550000 in
theorem physical_holomorphic_pole {s : ℕ} {F : Family s} (hF : Admissible F) {η : Fin s→ℂ} (hη : η∈parameterSet F) :
    ∃ r>0, ∃ σ>0, ∃ C>0, ∀ᶠ n : ℕ in atTop,∃ T : complexPlane n→ℂ,
      AnalyticOnNhd ℂ T (shapeBall n σ) ∧ ∀ v∈shapeBall n σ,
        T v∈ball (tau n:ℂ) r ∧
        edgeGamma (phase F) (fun z => F.chart z η) (T v) (fun i => windingCenter n+(v:Fin n→ℂ) i)=(n:ℂ)*((phase F:ℂ)*I) ∧
        deriv (windingField F η (v:Fin n→ℂ)) (T v)≠0 ∧ ‖T v-(tau n:ℂ)‖≤C*displacementSquare n v/(n:ℝ) ∧
        ∀ z∈closedBall (tau n:ℂ) r,windingField F η (v:Fin n→ℂ) z=0 → z=T v := by
  classical
  obtain ⟨r,hr,S,hS,C,hC,h⟩ := physical_moving_pole hF hη
  have hloc := (physical_scalar_origin hF hη).1.eventually_analyticAt
  obtain ⟨D,hD,hA⟩ := Metric.eventually_nhds_iff.mp hloc
  let σ := min S (min ((D/4)^2) (D/(4*C)))
  have hσ : 0<σ := lt_min hS (lt_min (by positivity) (by positivity))
  refine ⟨r,hr,σ,hσ,C,hC,?_⟩
  have ht := IsingBulk.Anisotropic.NegativeDominance.tau_complex_tendsto_zero.eventually (ball_mem_nhds (0:ℂ) (show 0<D/4 by positivity))
  have hd := IsingBulk.Anisotropic.NegativeDominance.winding_angle_complex_tendsto_zero.eventually (ball_mem_nhds (0:ℂ) (show 0<D/4 by positivity))
  filter_upwards [h,ht,hd,eventually_ge_atTop (1:ℕ)] with n hn ht hd hn'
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
