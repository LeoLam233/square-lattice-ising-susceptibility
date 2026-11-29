import IsingCommon.UISDCInteriorSite
import IsingCommon.UISDCComponents
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Arsinh

/-! Original full-lattice site summability, for the chosen double-circle
representative on every spectral-complement coupling. -/
noncomputable section
namespace LinIsing.UISDC.InteriorSite
open Set MeasureTheory Metric
open scoped Topology BigOperators

theorem safe_circle_gap {K : Coupling} {r : ℝ} (hs : safeRadius K r) :
    ∃ c>0,∀ v w' : ℂ,‖v‖=r → ‖w'‖=r → c≤‖dispersion K v w'‖ := by
  let E := sphere (0:ℂ) r ×ˢ sphere (0:ℂ) r
  have hc : IsCompact E := (isCompact_sphere _ _).prod (isCompact_sphere _ _)
  have hh : (r:ℂ)∈sphere (0:ℂ) r := by simp [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs.1]
  have hn : E.Nonempty := ⟨(r,r),hh,hh⟩
  have he {x : ℂ × ℂ} (hx : x∈E) : ‖x.1‖=r ∧ ‖x.2‖=r := by
    simpa only [E,mem_prod,mem_sphere,dist_zero_right] using hx
  have hfun : ContinuousOn (fun x : ℂ × ℂ => dispersion K x.1 x.2) E := by
    intro x hx
    obtain ⟨hv,hw⟩ := he hx
    have v0 : x.1≠0 := norm_pos_iff.mp (hv.symm ▸ hs.1)
    have w0 : x.2≠0 := norm_pos_iff.mp (hw.symm ▸ hs.1)
    exact ((SiteAnnulus.continuous_at (K:=K) v0 w0).comp
      (continuousAt_const.prodMk (continuousAt_id (x:=x)))).continuousWithinAt
  obtain ⟨x,hx,hmin⟩ := hc.exists_isMinOn hn hfun.norm
  obtain ⟨hv,hw⟩ := he hx
  refine ⟨‖dispersion K x.1 x.2‖,norm_pos_iff.mpr (hs.2.2 _ _ hv.ge (hv.le.trans hs.2.1.le)
    hw.ge (hw.le.trans hs.2.1.le)),?_⟩
  intro v w' h₁ h₂
  apply hmin (a:=(v,w'))
  exact ⟨by simpa using h₁,by simpa using h₂⟩

theorem bilateral_geometric {r : ℝ} (hr : 0≤r) (hr' : r<1) : Summable (fun a : ℤ => r^a.natAbs) := by
  have h := summable_geometric_of_lt_one hr hr'
  apply Summable.of_nat_of_neg_add_one
  · simpa using h
  · simpa only [Int.natAbs_neg,←Nat.cast_succ,Int.natAbs_natCast,pow_succ] using h.mul_right r

/-- Both original infinite site coordinates are summed absolutely for
any positive particle number. The actual chosen safe radius is used. -/
theorem chosen_site_summable {K : Coupling} (hK : K∉spectrum) {n : ℕ} (hn : n≠0) :
    Targets.absoluteSiteSum K n := by
  let r := circleRadius K
  have hs := SiteAnnulus.chosen_radius_safe hK
  obtain ⟨c,hc,hd⟩ := safe_circle_gap hs
  obtain ⟨A,hA,κ,_,h⟩ := fixed_double_site hs.1 hs.2.1
  let D := (A/c)^n/(n.factorial:ℝ)*Real.exp (-κ*(n:ℝ)^2)
  let q := r^n
  have hq : 0≤q := pow_nonneg hs.1.le _
  have hg := bilateral_geometric hq (pow_lt_one₀ hs.1.le hs.2.1 hn)
  have htwo := hg.mul_of_nonneg hg (fun _ => pow_nonneg hq _) (fun _ => pow_nonneg hq _)
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ (htwo.mul_left D)
  intro u
  simpa only [r,q,D,←pow_add,←pow_mul,Nat.mul_add] using h K c hc hd n u.1.natAbs u.2.natAbs

/-- The safe-radius and absolute-site clause of Theorem 2.1(ii), on its full domain. -/
theorem physical_site_clause (phase : Phase) {K : Coupling} (hK : K∈phaseDomain phase) :
    safeRadius K (circleRadius K) ∧ ∀ k,Targets.absoluteSiteSum K (particleIndex phase k) := by
  have data : ∃ x y : ℝ, realPhase phase x y := by
    cases phase with
    | high =>
      refine ⟨Real.arsinh (1/2)/2,Real.arsinh (1/2)/2,?_⟩
      have hp := Real.arsinh_pos_iff.mpr (show 0<(1/2:ℝ) by norm_num)
      simp only [realPhase,show 2*(Real.arsinh (1/2)/2)=Real.arsinh (1/2) by ring,Real.sinh_arsinh]
      exact ⟨half_pos hp,half_pos hp,by norm_num,by norm_num⟩
    | low =>
      refine ⟨1,1,by constructor <;> norm_num [realPhase]; nlinarith [Real.self_le_sinh_iff.mpr (show (0:ℝ)≤2 by norm_num)]⟩
  obtain ⟨x,y,hxy⟩ := data
  rw [Components.physical_component phase hxy] at hK
  have ho : K∉spectrum := connectedComponentIn_subset _ _ hK
  exact ⟨SiteAnnulus.chosen_radius_safe ho,fun k => chosen_site_summable ho (by cases phase <;> simp [particleIndex])⟩

end LinIsing.UISDC.InteriorSite
