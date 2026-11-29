import IsingCommon.UISDCLocalRoughDispersion
import IsingCommon.UISDCLocalPhysicalDispersion
import Mathlib.Analysis.Complex.Schwarz

/-! Common disks for the actual physical arcosh germs in the small-loss
coordinate. The given chart is assumed only jointly differentiable on
the original larger domain. Its boundedness and the strict imaginary
margin give constants independent of the family member. -/
namespace LinIsing.UISDC.Negative
noncomputable section
open Set Filter Complex Metric
open scoped Topology BigOperators

theorem scalar_family_rough_box {s : ℕ} {F : Family s} (hF : Admissible F) :
    ∃ R>0,∃ M>0,∃ a>0,∀ η∈parameterSet F,
      AnalyticOnNhd ℂ (roughScalar F η) (ball 0 R) ∧
      (∀ x∈ball (0:ℂ × ℂ) R,‖roughScalar F η x‖≤M) ∧
      a≤‖fderiv ℂ (roughScalar F η) (0,0) (1,0)‖ := by
  have data := hF
  obtain ⟨_,_,_,_,_,hR,_,_,⟨B,hB⟩,β,hβ,hmargin⟩ := data
  let b : ℂ := Real.cos (phase F)
  let A := max 1 B
  have hA : 0<A := zero_lt_one.trans_le (le_max_left _ _)
  have hsin := admissible_sine_pos hF
  have hphi := admissible_phase_bounds hF
  have hAr : AnalyticAt ℂ arcoshLift b := arcoshLift_analytic_at_angle hphi.1 hphi.2
  let M := ‖arcoshLift b‖+1
  have hM : 0<M := by dsimp [M];positivity
  have near := hAr.continuousAt.norm.eventually (gt_mem_nhds (show ‖arcoshLift b‖<M by dsimp [M];linarith))
  obtain ⟨u,hu,hball⟩ := Metric.mem_nhds_iff.mp (hAr.eventually_analyticAt.and near)
  let R := min F.radius (u/(4*A))
  have hR₀ : 0<R := lt_min hR (by positivity)
  refine ⟨R,hR₀,M,hM,β/Real.sin (phase F),div_pos hβ hsin,?_⟩
  intro η hη
  let W := fun x : ℂ × ℂ=>b+F.chart x.1 η*(x.1-x.2)
  have ds : DifferentiableOn ℂ (fun t=>F.chart t η) (ball 0 F.radius) :=
    fun t ht=>(chart_slice_differentiable hF hη ht).differentiableWithinAt
  have nearW (p : ℂ × ℂ) (hp : p∈ball 0 R) :
      AnalyticAt ℂ W p ∧ W p∈ball b u := by
    have hprod : ‖p.1‖<R ∧ ‖p.2‖<R := by
      exact ⟨(norm_fst_le p).trans_lt (mem_ball_zero_iff.mp hp),(norm_snd_le p).trans_lt (mem_ball_zero_iff.mp hp)⟩
    have ht : p.1∈ball (0:ℂ) F.radius := mem_ball_zero_iff.mpr (hprod.1.trans_le (min_le_left _ _))
    have hB₁ : ‖F.chart p.1 η‖≤A := (hB _ ht _ hη).trans (le_max_right _ _)
    have hb : AnalyticAt ℂ (fun t=>F.chart t η) p.1 := ds.analyticAt (isOpen_ball.mem_nhds ht)
    refine ⟨analyticAt_const.add ((hb.comp_of_eq analyticAt_fst rfl).mul (analyticAt_fst.sub analyticAt_snd)),?_⟩
    apply mem_ball.mpr
    have he : dist (W p) b=‖F.chart p.1 η‖*‖p.1-p.2‖ := by
      rw [dist_eq_norm];dsimp only [W];rw [add_sub_cancel_left,norm_mul]
    rw [he]
    have hsum := (norm_sub_le p.1 p.2).trans_lt (add_lt_add hprod.1 hprod.2)
    have hr : R≤u/(4*A) := min_le_right _ _
    have hru := (le_div_iff₀ (mul_pos (by norm_num : (0:ℝ)<4) hA)).mp hr
    calc _ ≤ A*‖p.1-p.2‖ := mul_le_mul_of_nonneg_right hB₁ (norm_nonneg _)
         _ < A*(R+R) := mul_lt_mul_of_pos_left hsum hA
         _ < u := by nlinarith only [hru,hu,mul_pos hR₀ hA]
  have good (p : ℂ × ℂ) (hp : p∈ball 0 R) :=
    hball (nearW p hp).2
  refine ⟨fun p hp=>((good p hp).1.comp (nearW p hp).1),
    fun p hp=>(good p hp).2.le,?_⟩
  rw [(rough_scalar_origin hF hη).2,(physical_scalar_origin hF hη).2,norm_div,norm_mul,norm_neg,norm_I,
    one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hsin]
  apply div_le_div_of_nonneg_right _ hsin.le
  have hi := hmargin η hη
  have hh : β≤|(F.chart 0 η).im| := by
    rw [abs_of_neg (hi.trans_lt (neg_lt_zero.mpr hβ))];linarith only [hi]
  exact hh.trans (Complex.abs_im_le_norm _)

theorem schwarz_inner_derivative {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup E] [NormedSpace ℂ E] {f : X→E} {R C : ℝ} (hR : 0<R)
    (h : AnalyticOnNhd ℂ f (ball 0 (2*R))) (hb : ∀ z∈ball 0 (2*R),‖f z‖≤C) :
    ∀ x∈ball 0 R,‖fderiv ℂ f x‖≤2*C/R := by
  intro x hx
  have incl : ball x R⊆ball 0 (2*R) := by
    intro z hz
    apply mem_ball.mpr
    exact (dist_triangle z x _).trans_lt ((add_lt_add (mem_ball.mp hz) (mem_ball.mp hx)).trans_eq (two_mul R).symm)
  have inclx : x∈ball 0 (2*R) := incl (mem_ball_self hR)
  have hd : DifferentiableOn ℂ f (ball x R) := fun z hz=>(h z (incl hz)).differentiableAt.differentiableWithinAt
  have hm : MapsTo f (ball x R) (closedBall (f x) (2*C)) := by
    intro z hz
    rw [mem_closedBall,dist_eq_norm]
    exact (norm_sub_le _ _).trans ((add_le_add (hb z (incl hz)) (hb x inclx)).trans_eq (two_mul C).symm)
  exact Complex.norm_fderiv_le_div_of_mapsTo_ball hd hm hR

theorem common_box_calculus {ι : Type*} {P : Set ι} {G : ι→ℂ × ℂ→ℂ} {S B : ℝ} (hS : 0<S) (hB : 0<B)
    (H : ∀ η∈P,AnalyticOnNhd ℂ (G η) (ball 0 S) ∧ ∀ z∈ball (0:ℂ × ℂ) S,‖G η z‖≤B) :
    ∃ r>0,∃ M>0,∀ η∈P,let g := G η
      AnalyticOnNhd ℂ g (ball 0 r) ∧ (∀ z∈ball (0:ℂ × ℂ) r,‖fderiv ℂ g z‖≤M) ∧
      ∀ p∈ball (0:ℂ × ℂ) r,∀ q∈ball (0:ℂ × ℂ) r,‖g q-g p-fderiv ℂ g p (q-p)‖≤M*‖q-p‖^2 := by
  let r := S/4
  let A := 2*B/(2*r)
  let M := max A (2*A/r)
  have hr : 0<r := by dsimp only [r];positivity
  have h₂ := mul_pos (by norm_num : (0:ℝ)<2) hr
  have hA : 0<A := div_pos (mul_pos (by norm_num) hB) h₂
  have hrad : 2*(2*r)=S := by dsimp only [r];ring
  have hsub : ball (0:ℂ × ℂ) r⊆ball 0 (2*r) := ball_subset_ball (by linarith only [hr])
  have sub : ball (0:ℂ × ℂ) (2*r)⊆ball 0 S := ball_subset_ball (by dsimp only [r];linarith only [hS])
  refine ⟨r,hr,M,hA.trans_le (le_max_left _ _),?_⟩
  intro η hη
  let g := G η
  obtain ⟨ha,hb⟩ := H η hη
  have der : ∀ z∈ball (0:ℂ × ℂ) (2*r),‖fderiv ℂ g z‖≤A :=
    schwarz_inner_derivative h₂ (by rw [hrad];exact ha) (by rw [hrad];exact hb)
  have hd₂ := schwarz_inner_derivative hr (f:=fderiv ℂ g) (fun z hz=>(ha z (sub hz)).fderiv) der
  have hL (x y : ℂ × ℂ) (hx : x∈ball 0 r) (hy : y∈ball 0 r) : ‖fderiv ℂ g y-fderiv ℂ g x‖≤M*‖y-x‖ :=
    (convex_ball (0:ℂ × ℂ) r).norm_image_sub_le_of_norm_fderiv_le
      (fun w hw=>(ha w (sub (hsub hw))).fderiv.differentiableAt)
      (fun w hw=>(hd₂ w hw).trans (le_max_right _ _)) hx hy
  refine ⟨fun w hw=>ha w (sub (hsub hw)),fun w hw=>(der w (hsub hw)).trans (le_max_left _ _),?_⟩
  intro p hp q hq
  have hseg := (convex_ball (0:ℂ × ℂ) r).segment_subset hp hq
  have hM : 0≤M := hA.le.trans (le_max_left _ _)
  have hh := (convex_segment p q).norm_image_sub_le_of_norm_fderiv_le'
    (fun w hw=>(ha w (sub (hsub (hseg hw)))).differentiableAt)
    (fun w hw=>(hL p w hp (hseg hw)).trans (mul_le_mul_of_nonneg_left (norm_sub_le_of_mem_segment hw) hM))
    (left_mem_segment ℝ p q) (right_mem_segment ℝ p q)
  simpa only [pow_two,mul_assoc] using hh

theorem common_phase_scalar_estimates {ι : Type*} {K : Set ι} (G : ι→ℂ × ℂ→ℂ)
    (box : ∃ R>0,∃ B>0,∃ a>0,∀ η∈K,AnalyticOnNhd ℂ (G η) (ball 0 R) ∧
      (∀ x∈ball (0:ℂ × ℂ) R,‖G η x‖≤B) ∧ a≤‖fderiv ℂ (G η) (0,0) (1,0)‖) :
    ∃ r>0,∃ M>0,∃ m>0,∀ η∈K,
      let g := G η
      let D := fderiv ℂ g (0,0)
      m≤‖D (1,0)‖ ∧ ‖D‖≤M ∧
      (∀ p∈ball (0:ℂ × ℂ) r,AnalyticAt ℂ g p ∧
        ‖fderiv ℂ g p (1,0)-D (1,0)‖≤‖D (1,0)‖/2) ∧
      (∀ p∈ball (0:ℂ × ℂ) r,∀ q∈ball (0:ℂ × ℂ) r,‖fderiv ℂ g q-fderiv ℂ g p‖≤M*‖q-p‖) ∧
      ∀ p∈ball (0:ℂ × ℂ) r,∀ q∈ball (0:ℂ × ℂ) r,‖g q-g p-fderiv ℂ g p (q-p)‖≤M*‖q-p‖^2 := by
  obtain ⟨S,hS,T,hT,a,ha,H⟩ := box
  let R := S/4
  let P := 2*T/(2*R)
  let Q := 2*P/R
  let M := max P Q
  have hR : 0<R := by dsimp [R];positivity
  have hP : 0<P := div_pos (mul_pos (by norm_num) hT) (mul_pos (by norm_num) hR)
  have hQ : 0<Q := div_pos (mul_pos (by norm_num) hP) hR
  have hM : 0<M := hP.trans_le (le_max_left _ _)
  let r := min R (a/(2*M))
  have hr : 0<r := lt_min hR (by positivity)
  refine ⟨r,hr,M,hM,a,ha,?_⟩
  intro η hη
  let g := G η
  let D := fderiv ℂ g (0,0)
  have hSR : 2*(2*R)=S := by dsimp only [R];ring
  obtain ⟨hhol,hbound,hslope⟩ := H η hη
  have hol : AnalyticOnNhd ℂ g (ball 0 (2*(2*R))) := by rw [hSR];exact hhol
  have hb : ∀ z∈ball 0 (2*(2*R)),‖g z‖≤T := by rw [hSR];exact hbound
  have h1 := schwarz_inner_derivative (mul_pos (by norm_num : (0:ℝ)<2) hR) hol hb
  have h2 := schwarz_inner_derivative hR (f:=fderiv ℂ g)
    (fun z hz=>(hol z (ball_subset_ball (by linarith only [hR] : 2*R≤2*(2*R)) hz)).fderiv) h1
  have inclR : ball (0:ℂ × ℂ) r⊆ball 0 R := ball_subset_ball (min_le_left _ _)
  have inclS : ball (0:ℂ × ℂ) r⊆ball 0 S := ball_subset_ball ((min_le_left _ _).trans (by dsimp only [R];linarith))
  have hL (p : ℂ × ℂ) (hp : p∈ball 0 r) (q : ℂ × ℂ) (hq : q∈ball 0 r) :
      ‖fderiv ℂ g q-fderiv ℂ g p‖≤M*‖q-p‖ :=
    (convex_ball (0:ℂ × ℂ) r).norm_image_sub_le_of_norm_fderiv_le
      (fun z hz=>(hhol z (inclS hz)).fderiv.differentiableAt)
      (fun z hz=>(h2 z (inclR hz)).trans (le_max_right _ _)) hp hq
  have hD : ‖D‖≤M := (h1 (0:ℂ × ℂ) (mem_ball_self (by linarith only [hR]))).trans (le_max_left _ _)
  refine ⟨hslope,hD,?_,hL,?_⟩
  · intro p hp
    refine ⟨hhol p (inclS hp),?_⟩
    have e := (fderiv ℂ g p-D).le_opNorm ((1,0):ℂ × ℂ)
    have hpr := mem_ball_zero_iff.mp hp
    have hrM := (le_div_iff₀ (mul_pos (by norm_num : (0:ℝ)<2) hM)).mp (min_le_right R (a/(2*M)))
    have hDp := hL 0 (mem_ball_self hr) p hp
    simp only [sub_zero] at hDp
    have ev : ‖fderiv ℂ g p (1,0)-D (1,0)‖≤‖fderiv ℂ g p-D‖ := by
      simpa [sub_apply,Prod.norm_def] using e
    exact (ev.trans hDp).trans (by nlinarith only [hrM,hslope,mul_le_mul_of_nonneg_left hpr.le hM.le])
  · intro p hp q hq
    have hseg := (convex_ball (0:ℂ × ℂ) r).segment_subset hp hq
    have hs : ∀ z∈segment ℝ p q,‖fderiv ℂ g z-fderiv ℂ g p‖≤M*‖q-p‖ :=
      fun z hz=>(hL p hp z (hseg hz)).trans (mul_le_mul_of_nonneg_left (norm_sub_le_of_mem_segment hz) hM.le)
    have hh := (convex_segment p q).norm_image_sub_le_of_norm_fderiv_le'
      (fun z hz=>(hhol z (inclS (hseg hz))).differentiableAt) hs (left_mem_segment ℝ p q) (right_mem_segment ℝ p q)
    simpa only [pow_two,mul_assoc] using hh

theorem physical_uniform_rough_scalar {s : ℕ} {F : Family s} (hF : Admissible F) :
    ∃ r>0,∃ M>0,∃ m>0,∀ η∈parameterSet F,
      let g := roughScalar F η
      let D := fderiv ℂ g (0,0)
      m≤‖D (1,0)‖ ∧ ‖D‖≤M ∧
      (∀ p∈ball (0:ℂ × ℂ) r,AnalyticAt ℂ g p ∧
        ‖fderiv ℂ g p (1,0)-D (1,0)‖≤‖D (1,0)‖/2) ∧
      (∀ p∈ball (0:ℂ × ℂ) r,∀ q∈ball (0:ℂ × ℂ) r,‖fderiv ℂ g q-fderiv ℂ g p‖≤M*‖q-p‖) ∧
      ∀ p∈ball (0:ℂ × ℂ) r,∀ q∈ball (0:ℂ × ℂ) r,‖g q-g p-fderiv ℂ g p (q-p)‖≤M*‖q-p‖^2 :=
  common_phase_scalar_estimates (roughScalar F) (scalar_family_rough_box hF)

end
end LinIsing.UISDC.Negative
