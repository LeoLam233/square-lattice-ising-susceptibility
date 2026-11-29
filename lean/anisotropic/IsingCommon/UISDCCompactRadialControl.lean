import IsingCommon.UISDCManuscriptCollarJets
import IsingCommon.UISDCNormalSeries
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-! Bounds on the complete transfer-power sum at the first singular
order. The exponent lies in (0,1], including the half-integer case.
Compact auxiliary parameters use a larger polydisk, Schwarz's estimate,
and a finite covering of the original compact set. -/
namespace LinIsing.UISDC.Noncollinear
noncomputable section
open Set Metric Complex Filter MeasureTheory
open scoped Topology BigOperators

theorem first_power_laplace {v a : ℝ} (hv : 0<v) (hv₁ : v≤1) (ha : 0<a) :
    Summable (fun L : ℕ=>((L+1:ℕ):ℝ)^(v-1)*Real.exp (-(a*((L+1:ℕ):ℝ)))) ∧
    (∑' L : ℕ,((L+1:ℕ):ℝ)^(v-1)*Real.exp (-(a*((L+1:ℕ):ℝ))))
      ≤((1/a)^v)*Real.Gamma v := by
  let f:=fun x : ℝ=>x^(v-1)*Real.exp (-(a*x))
  let g:=fun x : ℝ=>f (max 1 x)
  have hanti {x y : ℝ} (hx : 0<x) (hxy : x≤y) : f y≤f x := by
    exact mul_le_mul (Real.rpow_le_rpow_of_nonpos hx hxy (sub_nonpos.mpr hv₁))
      (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hxy ha.le)))
      (Real.exp_pos _).le (Real.rpow_nonneg hx.le _)
  have ha' : AntitoneOn g (Ici 0) := fun x _ y _ hxy=>
    hanti (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) (max_le_max_left 1 hxy)
  have hfin : IntegrableOn f (Ioi 0) := .of_integral_ne_zero (by
    change ∫ x in Ioi (0:ℝ),x^(v-1)*Real.exp (-(a*x))≠0
    rw [Real.integral_rpow_mul_exp_neg_mul_Ioi hv ha]
    exact mul_ne_zero (Real.rpow_pos_of_pos (one_div_pos.mpr ha) _).ne' (Real.Gamma_pos_of_pos hv).ne')
  have hgc : Continuous g := (((continuous_const.max continuous_id).rpow_const
    (fun x=>Or.inl (ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left 1 x))))).mul
    (Real.continuous_exp.comp (continuous_const.mul (continuous_const.max continuous_id)).neg))
  have hnn {x : ℝ} (hx : 0<x) : 0≤f x :=
    mul_nonneg (Real.rpow_nonneg hx.le _) (Real.exp_pos _).le
  have hgn (x : ℝ) : 0≤g x := hnn (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
  have hg : IntegrableOn g (Ioi 0) := hfin.mono' hgc.aestronglyMeasurable (by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with x hx
    rw [Real.norm_of_nonneg (hgn x)]
    exact hanti hx (le_max_right _ _))
  have hcmp : (∫ x in Ioi (0:ℝ),g x)≤∫ x in Ioi (0:ℝ),f x :=
    integral_mono_ae hg hfin (by
      filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with x hx
      exact hanti hx (le_max_right _ _))
  have ht:=ha'.tsum_add_one_le_integral hg (fun x _=>hgn x)
  have hs:Summable (fun L : ℕ=>g ((L+1:ℕ):ℝ)) :=
    (summable_nat_add_iff 1).mpr (ha'.summable_of_integrableOn_Ioi_zero hg (fun x _=>hgn x))
  have e (L : ℕ) : g ((L+1:ℕ):ℝ)=f ((L+1:ℕ):ℝ) := by
    dsimp only [g]
    rw [max_eq_right (by exact_mod_cast Nat.succ_pos L)]
  refine ⟨hs.congr e,?_⟩
  exact (tsum_congr e).ge.trans ((ht.trans hcmp).trans_eq (Real.integral_rpow_mul_exp_neg_mul_Ioi hv ha))

theorem first_power_scaled {v c ε : ℝ} (hv : 0<v) (hv₁ : v≤1) (hc : 0<c) (he : 0<ε) :
    ε^v*(∑' L : ℕ,((L+1:ℕ):ℝ)^(v-1)*Real.exp (-(c*ε*((L+1:ℕ):ℝ))))≤
      (1/c)^v*Real.Gamma v := by
  have h:=mul_le_mul_of_nonneg_left (first_power_laplace hv hv₁ (mul_pos hc he)).2 (Real.rpow_nonneg he.le v)
  apply h.trans_eq
  rw [←mul_assoc,←Real.mul_rpow he.le (one_div_pos.mpr (mul_pos hc he)).le,
      show ε*(1/(c*ε))=1/c by field_simp [hc.ne',he.ne']]

theorem uniform_compact_of_local_lipschitz {X : Type*} [PseudoMetricSpace X]
    {ι : Type*} {l : Filter ι} [l.NeBot] {K : Set X} (hK : IsCompact K)
    {f : ι→X→ℂ} {g : X→ℂ} {r M : ℝ} (hr : 0<r) (hM : 0≤M)
    (hp : ∀ x∈K,Tendsto (fun t=>f t x) l (𝓝 (g x)))
    (hlip : ∀ᶠ t in l,∀ x∈K,∀ y∈K,dist x y<r → dist (f t x) (f t y)≤M*dist x y) :
    TendstoUniformlyOn f g l K := by
  have hg {x y : X} (hx : x∈K) (hy : y∈K) (hxy : dist x y<r) :
      dist (g x) (g y)≤M*dist x y :=
    le_of_tendsto ((hp x hx).dist (hp y hy)) (hlip.mono fun _ h=>h x hx y hy hxy)
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε he
  let δ:=min r (ε/(3*(M+1)))
  have hδ : 0<δ := lt_min hr (div_pos he (by positivity))
  obtain ⟨S,hSK,hS,hcover⟩:=hK.finite_cover_balls hδ
  have hpoints : ∀ᶠ t in l,∀ a∈hS.toFinset,dist (g a) (f t a)<ε/3 := by
    apply (eventually_all_finset _).2
    intro a ha
    have hz : a∈K := hSK (hS.mem_toFinset.mp ha)
    exact ((hp a hz).eventually (ball_mem_nhds _ (show 0<ε/3 by positivity))).mono
      (fun t ht=>by simpa only [mem_ball,dist_comm] using ht)
  filter_upwards [hpoints,hlip] with t ht hd
  intro x hx
  obtain ⟨a,ha,hax⟩:=mem_iUnion₂.mp (hcover hx)
  have hm := mem_ball.mp hax
  have hxr : dist x a<r := hm.trans_le (min_le_left _ _)
  have hc : M*dist x a<ε/3 := by
    have := (lt_div_iff₀ (by positivity : 0<3*(M+1))).mp (hm.trans_le (min_le_right _ _))
    nlinarith [show 0≤dist x a from dist_nonneg]
  calc
    dist (g x) (f t x)≤dist (g x) (g a)+dist (g a) (f t a)+dist (f t a) (f t x) :=
      (dist_triangle _ (g a) _).trans (by linarith only [dist_triangle (g a) (f t a) (f t x)])
    _<ε := by
      rw [dist_comm (f t a) (f t x)]
      linarith only [hg hx (hSK ha) hxr,ht a (hS.mem_toFinset.mpr ha),hd x hx a (hSK ha) hxr,hc]

theorem uniform_compact_holomorphic_family {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {ι : Type*} {l : Filter ι} [l.NeBot] {K : Set X} (hK : IsCompact K)
    {U : Set X} (hU : IsOpen U) (hKU : K⊆U)
    {f : ι→X→ℂ} {g : X→ℂ} {M : ℝ} (hM : 0≤M)
    (hp : ∀ x∈K,Tendsto (fun t=>f t x) l (𝓝 (g x)))
    (hb : ∀ᶠ t in l,DifferentiableOn ℂ (f t) U ∧ ∀ x∈U,‖f t x‖≤M) :
    TendstoUniformlyOn f g l K := by
  obtain ⟨a,ha,hT⟩:=hK.exists_cthickening_subset_open hU hKU
  let r:=a/3
  have hr:0<r := div_pos ha (by norm_num)
  apply uniform_compact_of_local_lipschitz hK hr (show 0≤M/r by positivity) hp
  filter_upwards [hb] with t ht
  intro x hx y _ hxy
  have hball {z : X} (hz : z∈ball x r) : closedBall z r⊆U := by
    intro w hw
    apply hT
    apply closedBall_subset_cthickening hx a
    apply mem_closedBall.mpr
    exact (dist_triangle w z x).trans ((add_le_add (mem_closedBall.mp hw) (mem_ball.mp hz).le).trans
      (by dsimp [r];linarith))
  have hd (z : X) (hz : z∈ball x r) := ht.1.differentiableAt
    (hU.mem_nhds (hball hz (mem_closedBall_self hr.le)))
  have hbound (z : X) (hz : z∈ball x r) : ‖fderiv ℂ (f t) z‖≤M/r :=
    norm_fderiv_cauchy hr (fun w hw=>ht.1.differentiableAt (hU.mem_nhds (hball hz hw)))
      (fun w hw=>ht.2 _ (hball hz hw))
  have he := (convex_ball x r).norm_image_sub_le_of_norm_fderiv_le
    (fun z hz=>hd z hz) hbound (mem_ball_self hr)
    (mem_ball.mpr (by simpa [dist_comm] using hxy))
  simpa only [dist_eq_norm,norm_sub_rev] using he

end
end LinIsing.UISDC.Noncollinear
