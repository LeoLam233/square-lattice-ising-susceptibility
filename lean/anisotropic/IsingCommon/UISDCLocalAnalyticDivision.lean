import Mathlib.Analysis.Analytic.ConvergenceRadius
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Normed.Module.Multilinear.Curry
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Tactic

/-! Division of a joint analytic germ by its last coordinate after
subtracting the value on the coordinate hyperplane. The convergent
quotient is constructed term by term with a positive common radius. -/
namespace LinIsing.UISDC.AnalyticDivision
noncomputable section
open Set Filter Metric
open scoped Topology BigOperators NNReal ENNReal
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
abbrev X (E : Type*) := E × ℂ
abbrev Series (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] :=
  FormalMultilinearSeries ℂ (X E) ℂ

def projection (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] : X E →L[ℂ] X E :=
  (ContinuousLinearMap.fst ℂ E ℂ).prod 0

theorem projection_le_one : ‖projection E‖≤1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  change ‖(x.1,(0:ℂ))‖≤1*‖x‖
  simp only [Prod.norm_def,norm_zero,max_eq_left (norm_nonneg _),one_mul]
  exact le_max_left _ _

private def selector {n : ℕ} (i : Fin (n+1)) (j : Fin n) : X E →L[ℂ] X E :=
  if i.succAbove j < i then ContinuousLinearMap.id ℂ (X E) else projection E

private theorem selector_le_one {n : ℕ} (i : Fin (n+1)) (j : Fin n) : ‖selector (E:=E) i j‖≤1 := by
  by_cases h : i.succAbove j < i
  · simpa only [selector,ite_eq_left h] using ContinuousLinearMap.norm_id_le (𝕜:=ℂ) (E:=X E)
  · simpa only [selector,ite_eq_right h] using projection_le_one (E:=E)

private def dividedTerm (p : Series E) (n : ℕ) (i : Fin (n+1)) :
    ContinuousMultilinearMap ℂ (fun _ : Fin n => X E) ℂ :=
  ((p (n+1)).curryMid i (0,1)).compContinuousLinearMap (selector i)

def dividedSeries (p : Series E) : Series E := fun n => ∑ i,dividedTerm p n i

theorem coefficient_bound (p : Series E) (n : ℕ) : ‖dividedSeries p n‖≤(n+1:ℕ)*‖p (n+1)‖ := by
  have ht (i : Fin (n+1)) : ‖dividedTerm p n i‖≤‖p (n+1)‖ := by
    let g := (p (n+1)).curryMid i
    have hg : ‖g (0,1)‖≤‖p (n+1)‖ := by
      simpa only [g, ContinuousMultilinearMap.norm_curryMid,Prod.norm_def,norm_zero,norm_one,
        max_eq_right zero_le_one,mul_one] using g.le_opNorm (0,1)
    have hmul : ∏ j,‖selector (E:=E) i j‖≤1 := Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
      (fun j _ => selector_le_one i j)
    exact ((g (0,1)).norm_compContinuousLinearMap_le _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) hmul).trans hg)
  calc
    _ ≤ ∑ i,‖dividedTerm p n i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin (n+1), ‖p (n+1)‖ := Finset.sum_le_sum fun i _ => ht i
    _ = _ := by simp

private theorem nat_linear_le_geometric (n : ℕ) : (n+1:ℝ)≤2^n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [pow_succ]
    push_cast
    linarith [one_le_pow₀ (show 1≤(2:ℝ) by norm_num) (n:=n)]

theorem radius_pos (p : Series E) (hp : 0<p.radius) : 0<(dividedSeries p).radius := by
  obtain ⟨r,h₀,hr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hp
  have hr₀ : 0<(r:ℝ) := by exact_mod_cast (ENNReal.coe_pos.mp h₀)
  obtain ⟨C,hC,hb⟩ := p.norm_mul_pow_le_of_lt_radius hr
  let s : ℝ≥0 := r/2
  have hs : 0<s := div_pos (ENNReal.coe_pos.mp h₀) (by norm_num)
  apply (ENNReal.coe_pos.mpr hs).trans_le ((dividedSeries p).le_radius_of_bound (C/(r:ℝ)) _)
  intro n
  have he : (s:ℝ)=(r:ℝ)/2 := by simp [s]
  have hn : ((n+1:ℕ):ℝ)*(s:ℝ)^n≤(r:ℝ)^n := by
    rw [he,div_pow]
    have hp2 : 0<(2:ℝ)^n := by positivity
    calc
      _ = ((n+1:ℕ):ℝ)/(2:ℝ)^n * (r:ℝ)^n := by ring
      _ ≤ 1*(r:ℝ)^n := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact (div_le_one hp2).mpr (by simpa using nat_linear_le_geometric n)
      _ = _ := one_mul _
  have hprod := mul_le_mul_of_nonneg_right (coefficient_bound p n) (pow_nonneg s.coe_nonneg n)
  have hnext := hb (n+1)
  rw [pow_succ] at hnext
  apply (le_div_iff₀ hr₀).mpr
  calc
    _ ≤ ((n+1:ℕ)*‖p (n+1)‖*(s:ℝ)^n)*(r:ℝ) := mul_le_mul_of_nonneg_right hprod hr₀.le
    _ = ‖p (n+1)‖*(((n+1:ℕ):ℝ)*(s:ℝ)^n)*(r:ℝ) := by ring
    _ ≤ ‖p (n+1)‖*(r:ℝ)^n*(r:ℝ) := by gcongr
    _ ≤ C := by linarith

private theorem telescoping_term (p : Series E) (n : ℕ) (i : Fin (n+1)) (x : X E) :
    (p (n+1)) (fun j => if j < i then x else if i=j then x-projection E x else projection E x)=
      x.2*(dividedTerm p n i (fun _ => x)) := by
  let m : Fin n→X E := fun j => selector i j x
  have hy : x-projection E x = x.2 • ((0,1):X E) := by
    apply Prod.ext <;> simp [projection]
  have hfun : (fun j => if j < i then x else if i=j then x-projection E x else projection E x)=
      i.insertNth (x.2 • ((0,1):X E)) m := by
    funext j
    apply (i.forall_iff_succAbove).mpr ?_ j
    constructor
    · simp [hy]
    · intro k
      have hne := i.succAbove_ne k
      simp only [Fin.insertNth_apply_succAbove,ite_eq_right hne.symm,m,selector]
      by_cases h : i.succAbove k < i <;> simp [h]
  rw [hfun]
  change (p (n+1)).curryMid i (x.2 • ((0,1):X E)) m=_
  rw [map_smul]
  simp [dividedTerm,m,smul_eq_mul]

theorem homogeneous_difference (p : Series E) (n : ℕ) (x : X E) :
    (p (n+1)) (fun _ => x) - p (n+1) (fun _ => projection E x)=
      x.2*dividedSeries p n (fun _ => x) := by
  have he := (p (n+1)).toMultilinearMap.map_sub_map_piecewise
    (fun _ => x) (fun _ => projection E x) Finset.univ
  simp only [Finset.piecewise_univ,Finset.mem_univ,true_implies,ContinuousMultilinearMap.coe_coe] at he
  apply he.trans
  change _=x.2*((∑ i, dividedTerm p n i) (fun _ => x))
  rw [sum_apply,Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => telescoping_term p n i x)

/-- A joint holomorphic quotient. No a priori division or removable
singularity theorem with variable parameters is assumed. -/
theorem divide_coordinate {F : X E → ℂ} (hF : AnalyticAt ℂ F 0) :
    ∃ U : X E→ℂ, AnalyticAt ℂ U 0 ∧
      ∀ᶠ y in 𝓝 0, F y=F (y.1,0)+y.2*U y := by
  obtain ⟨p,hp⟩ := hF
  let q := dividedSeries p
  have hq := (q.hasFPowerSeriesOnBall (radius_pos p hp.radius_pos)).hasFPowerSeriesAt
  have hp' : ∀ᶠ y in 𝓝 (0:X E), HasSum (fun n : ℕ => p n fun _ => y) (F y) := by
    simpa only [zero_add] using hp.eventually_hasSum
  have hq' : ∀ᶠ y in 𝓝 (0:X E), HasSum (fun n : ℕ => q n fun _ => y) (q.sum y) := by
    simpa only [zero_add] using hq.eventually_hasSum
  have ht : Tendsto (projection E) (𝓝 0) (𝓝 0) := by simpa using (projection E).continuous.tendsto 0
  refine ⟨q.sum,⟨q,hq⟩,?_⟩
  filter_upwards [hp',ht.eventually hp',hq'] with y hy hy₀ hU
  let diff := fun n : ℕ => (p n fun _ => y)-(p n fun _ => projection E y)
  have hs : Summable diff := (hy.sub hy₀).summable
  have hzero : diff 0=0 := by
    unfold diff
    have e : (fun _ : Fin 0 => y)=(fun _ : Fin 0 => projection E y) := funext Fin.elim0
    simp only [e,sub_self]
  have hdiff : F y-F (projection E y)=y.2 * q.sum y := by
    rw [←(hy.sub hy₀).tsum_eq]
    change (∑' n,diff n)=_
    rw [hs.tsum_eq_zero_add,hzero,zero_add,←hU.tsum_eq,←tsum_mul_left]
    exact tsum_congr (fun n => homogeneous_difference p n y)
  change F y=F (projection E y)+_
  linear_combination hdiff

/-- If the analytic zero graph has actually been constructed, division
gives a joint analytic factor with its actual value at the origin. -/
theorem factor_along_root {D : X E→ℂ} {pole : E→ℂ} {d : ℂ}
    (hD : AnalyticAt ℂ D 0) (hg : AnalyticAt ℂ pole 0) (hg₀ : pole 0=0)
    (hroot : ∀ᶠ v in 𝓝 0, D (v,pole v)=0)
    (hd : HasDerivAt (fun z : ℂ => D (0,z)) d 0) :
    ∃ U : X E→ℂ, AnalyticAt ℂ U 0 ∧ U 0=d ∧
      ∀ᶠ y in 𝓝 0, D y=U y*(y.2-pole y.1) := by
  let shift := fun y : X E => (y.1,pole y.1+y.2)
  let undo := fun y : X E => (y.1,y.2-pole y.1)
  have hshift : AnalyticAt ℂ shift 0 := analyticAt_fst.prod
    ((hg.comp (x:=0) analyticAt_fst).add analyticAt_snd)
  have hundo : AnalyticAt ℂ undo 0 := analyticAt_fst.prod
    (analyticAt_snd.sub (hg.comp (x:=0) analyticAt_fst))
  have hshift0 : shift 0=0 := by change ((0:E),pole 0+0)=0; rw [hg₀,add_zero]; rfl
  have hundo0 : undo 0=0 := by change ((0:E),0-pole 0)=0; rw [hg₀,sub_zero]; rfl
  have hD' : AnalyticAt ℂ (D ∘ shift) 0 := hD.comp_of_eq hshift hshift0
  obtain ⟨V,hV,hfactor⟩ := divide_coordinate hD'
  let U := V ∘ undo
  have hU : AnalyticAt ℂ U 0 := hV.comp_of_eq hundo hundo0
  have hfactor' : ∀ᶠ y : X E in 𝓝 0,D y=U y*(y.2-pole y.1) := by
    have ht : Tendsto undo (𝓝 0) (𝓝 0) := by simpa only [hundo0] using hundo.continuousAt.tendsto
    have ht₁ : Tendsto (fun y : X E => y.1) (𝓝 0) (𝓝 0) := continuous_fst.tendsto 0
    filter_upwards [ht.eventually hfactor,ht₁.eventually hroot] with y hy hyr
    simpa only [U,Function.comp_apply,shift,undo,add_sub_cancel_left,add_sub_cancel,
      add_zero,hyr,zero_add,mul_comm] using hy
  refine ⟨U,hU,?_,hfactor'⟩
  let ax := fun z : ℂ => ((0:E),z)
  have hax : AnalyticAt ℂ ax 0 := analyticAt_const.prod analyticAt_id
  have hax0 : ax 0=0 := rfl
  have ht : Tendsto ax (𝓝 0) (𝓝 0) := by simpa only [hax0] using hax.continuousAt.tendsto
  have he : (fun z : ℂ => D (0,z)) =ᶠ[𝓝 0] fun z => U (ax z)*z := by
    filter_upwards [ht.eventually hfactor'] with z hz
    simpa only [ax,hg₀,sub_zero] using hz
  have hu := ((hU.comp_of_eq hax hax0).differentiableAt.hasDerivAt.mul (hasDerivAt_id (0:ℂ)))
  have hd' := hd.congr_of_eventuallyEq he.symm
  simpa only [mul_zero,zero_add,id_eq,mul_one,Function.comp_apply,hax0] using hu.unique hd'


end
end LinIsing.UISDC.AnalyticDivision
