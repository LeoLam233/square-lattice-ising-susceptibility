import IsingCommon.ISOFiniteJetGerm

/-! Actual smaller particle orders extend holomorphically across x,
including N=1. Consequently each of their energy derivatives is bounded
on every common tilted ray. -/
namespace LinIsing.ISO
noncomputable section
open Set Filter Complex Metric MeasureTheory
open scoped Topology BigOperators

theorem ray_bound_from_upper_extension {f g : ℂ → ℂ} {x ε R : ℝ} (he : 0<ε) (hR : 0<R)
    (hg : AnalyticAt ℂ g (x:ℂ)) (hid : EqOn g f (ball (x:ℂ) R ∩ openUpper)) (j : ℕ) :
    boundedOnRay (iteratedDeriv j f) x ε := by
  obtain ⟨C,hC⟩ := bounded_analytic_ray he hg j
  let U := ball (x:ℂ) R ∩ openUpper
  have hU : IsOpen U := isOpen_ball.inter (isOpen_lt continuous_const continuous_im)
  have hmem : U∈𝓝[openUpper] (x:ℂ) := inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hR)) self_mem_nhdsWithin
  refine ⟨C,?_⟩
  filter_upwards [hC,(tilted_ray_upper he).eventually hmem] with t hc ht
  have hgf : g=ᶠ[𝓝 (ray x ε t)] f := Filter.eventually_of_mem (hU.mem_nhds ht) (fun z hz => hid hz)
  rw [←hgf.iteratedDeriv_eq j]; exact hc

theorem nonresonant_particle_extension {m : ℕ} (hm : 0<m) (σ : Sign) {x : ℝ} (hx : 0<x) (h₂ : x<2)
    (hno : ∀ θ,onGrid σ (m+1) θ → x≠1+Real.cos θ) (hn : ∀ q,¬isCollision σ x (m+1) q) :
    ∃ g : ℂ → ℂ,∃ R>0,AnalyticAt ℂ g (x:ℂ) ∧ EqOn g (particleCoefficient σ (m+1)) (ball (x:ℂ) R ∩ openUpper) := by
  obtain ⟨s,hs,hg⟩ := physical_fixed_graph_germ hm σ hx h₂ hno
  obtain ⟨r,hr,ha⟩ := physical_regular_graph_integral hm σ hx h₂ hno
  let v := min s r/2
  have hv : 0<v := half_pos (lt_min hs hr)
  have hvs : v≤s := ((half_lt_self (lt_min hs hr)).trans_le (min_le_left _ _)).le
  have hvr : v≤r := ((half_lt_self (lt_min hs hr)).trans_le (min_le_right _ _)).le
  obtain ⟨ρ,hρ,_,hident⟩ := hg v ⟨hv,hvs⟩
  obtain ⟨δ,hδ,hA⟩ := ha v ⟨hv,hvr⟩ (angularCube m) (cube_compact m) Subset.rfl (fun _ _ q hq => (hn q hq).elim)
  have heq : regularGraphIntegral σ x v (angularCube m) (fun _ => 1)=constrainedGraphCoefficient (m:=m) σ x v := by
    funext E; simp [regularGraphIntegral,constrainedGraphCoefficient]
  have h := hA (fun _ => 1) measurable_const (fun _ _ => ⟨zero_le_one,le_rfl⟩) (x:ℂ) (mem_ball_self hδ)
  rw [heq] at h
  exact ⟨_,ρ,hρ,h,hident⟩

theorem one_particle_extension (σ : Sign) {x : ℝ} (hx : 0<x) (h₂ : x<2) :
    ∃ g : ℂ → ℂ,∃ R>0,AnalyticAt ℂ g (x:ℂ) ∧ EqOn g (particleCoefficient σ 1) (ball (x:ℂ) R ∩ openUpper) := by
  let g := fun E : ℂ => (E-2*signValue σ)⁻¹
  have hne : (x:ℂ)-2*signValue σ≠0 := by
    intro h
    have hr := congrArg Complex.re h
    cases σ <;> simp [signValue] at hr <;> linarith
  refine ⟨g,1,zero_lt_one,(analyticAt_id.sub analyticAt_const).inv hne,?_⟩
  intro E hE
  exact (one_particle_exact (Or.inl (show 0<E.im from hE.2).ne') σ).symm

theorem order_without_collision_extension {n : ℕ} (hn : 0<n) (σ : Sign) {x : ℝ} (hx : 0<x) (h₂ : x<2)
    (hno : ∀ θ,onGrid σ n θ → x≠1+Real.cos θ) (hnc : ∀ q,¬isCollision σ x n q) :
    ∃ g : ℂ → ℂ,∃ R>0,AnalyticAt ℂ g (x:ℂ) ∧ EqOn g (particleCoefficient σ n) (ball (x:ℂ) R ∩ openUpper) := by
  cases n with
  | zero => omega
  | succ m =>
    cases m with
    | zero => exact one_particle_extension σ hx h₂
    | succ m => exact nonresonant_particle_extension (Nat.succ_pos m) σ hx h₂ hno hnc

end
end LinIsing.ISO
