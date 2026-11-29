import IsingCommon.UISDCLocalPeriodScalar
import IsingCommon.UISDCNormalSeries

/-! A real physical rectangle fixes the holomorphic germ of a two-coupling
function. Separate one-variable uniqueness first fills a complex bidisk.
The identity theorem then propagates equality in its connected domain. -/
noncomputable section
namespace LinIsing.UISDC.RealLattice
open Set Complex Filter Metric
open scoped Topology

theorem real_disk_identity {f g : ℂ→ℂ} {a r : ℝ} (hr : 0<r)
    (hf : AnalyticOnNhd ℂ f (ball (a:ℂ) r)) (hg : AnalyticOnNhd ℂ g (ball (a:ℂ) r))
    (he : ∀ x : ℝ,dist x a<r → f x=g x) : EqOn f g (ball (a:ℂ) r) := by
  apply IsingBulk.Anisotropic.analytic_eqOn_of_real_interval hf hg (convex_ball _ _).isPreconnected
    (a:=a-r) (b:=a+r) (by linarith)
  · intro x hx
    rw [mem_ball,Complex.isometry_ofReal.dist_eq,Real.dist_eq,abs_lt]
    exact ⟨by linarith only [hx.1],by linarith only [hx.2]⟩
  · intro x hx
    apply he
    rw [Real.dist_eq,abs_lt]
    exact ⟨by linarith only [hx.1],by linarith only [hx.2]⟩

theorem slices_on_bidisk {D : Set Coupling} {f : Coupling→ℂ} (hf : DifferentiableOn ℂ f D)
    {a b : ℂ} {r : ℝ} (sub : ball a r×ˢball b r⊆D) :
    (∀ w∈ball b r,AnalyticOnNhd ℂ (fun z=>f (z,w)) (ball a r)) ∧
    (∀ z∈ball a r,AnalyticOnNhd ℂ (fun w=>f (z,w)) (ball b r)) := by
  constructor
  · intro w hw
    exact (hf.comp (differentiable_id.prodMk (differentiable_const w)).differentiableOn
      (fun _ hz=>sub ⟨hz,hw⟩)).analyticOnNhd isOpen_ball
  · intro z hz
    exact (hf.comp ((differentiable_const z).prodMk differentiable_id).differentiableOn
      (fun _ hw=>sub ⟨hz,hw⟩)).analyticOnNhd isOpen_ball

theorem bidisk_propagation {D : Set Coupling} (hD : IsOpen D) (hc : IsPreconnected D)
    {f g : Coupling→ℂ} (hf : DifferentiableOn ℂ f D) (hg : DifferentiableOn ℂ g D)
    {p : Coupling} (hp : p∈D) (he : f=ᶠ[𝓝 p]g) : EqOn f g D := by
  let E:={p : Coupling | f=ᶠ[𝓝 p]g}
  have closed : closure E∩D⊆E := by
    intro p hp'
    obtain ⟨r,hr,hrD⟩:=Metric.mem_nhds_iff.mp (hD.mem_nhds hp'.2)
    have B : ball p.1 r×ˢball p.2 r⊆D:=by rwa [ball_prod_same]
    obtain ⟨v,hv,hev⟩:=mem_closure_iff_nhds.mp hp'.1 _ (ball_mem_nhds p hr)
    have hv' : v∈ball p.1 r×ˢball p.2 r := by rwa [ball_prod_same]
    obtain ⟨s,hs,hsE⟩:=Metric.mem_nhds_iff.mp (show f=ᶠ[𝓝 v]g from hev)
    have same : ball v.1 s×ˢball v.2 s⊆{p | f p=g p}:=by rwa [ball_prod_same]
    have F:=slices_on_bidisk hf B
    have G:=slices_on_bidisk hg B
    have first {w : ℂ} (hw : w∈ball p.2 r) (hwv : w∈ball v.2 s) :
        EqOn (fun z=>f (z,w)) (fun z=>g (z,w)) (ball p.1 r) := by
      apply (F.1 w hw).eqOn_of_preconnected_of_eventuallyEq (G.1 w hw) (convex_ball _ _).isPreconnected hv'.1
      filter_upwards [ball_mem_nhds v.1 hs] with z hz
      exact same ⟨hz,hwv⟩
    have both {z : ℂ} (hz : z∈ball p.1 r) :
        EqOn (fun w=>f (z,w)) (fun w=>g (z,w)) (ball p.2 r) := by
      apply (F.2 z hz).eqOn_of_preconnected_of_eventuallyEq (G.2 z hz) (convex_ball _ _).isPreconnected hv'.2
      filter_upwards [ball_mem_nhds v.2 hs,isOpen_ball.mem_nhds hv'.2] with w hw hw'
      exact first hw' hw hz
    have hN : ball p.1 r×ˢball p.2 r∈𝓝 p:=by rw [ball_prod_same];exact ball_mem_nhds p hr
    exact Filter.eventually_of_mem hN (fun q hq=>both hq.1 hq.2)
  have sub : D⊆E:=hc.subset_of_closure_inter_subset isOpen_setOfPred_eventually_nhds ⟨p,hp,he⟩ closed
  intro q hq
  exact @mem_of_mem_nhds Coupling _ q {q | f q=g q} (sub hq)

theorem physical_rectangle_identity {D : Set Coupling} (hD : IsOpen D) (hc : IsPreconnected D)
    {f g : Coupling→ℂ} (hf : DifferentiableOn ℂ f D) (hg : DifferentiableOn ℂ g D)
    {a b : ℝ} (hp : ((a:ℂ),(b:ℂ))∈D)
    (hR : ∀ᶠ p : ℝ×ℝ in 𝓝 (a,b),f (p.1,p.2)=g (p.1,p.2)) : EqOn f g D := by
  obtain ⟨u,hu,hU⟩:=Metric.mem_nhds_iff.mp (hD.mem_nhds hp)
  obtain ⟨v,hv,hV⟩:=Metric.mem_nhds_iff.mp hR
  let r:=min u v
  have hr : 0<r:=lt_min hu hv
  have sub {z w : ℂ} (hz : z∈ball (a:ℂ) r) (hw : w∈ball (b:ℂ) r) : (z,w)∈D :=
    hU ((ball_prod_same (a:ℂ) (b:ℂ) u) ▸ (show (z,w)∈ball (a:ℂ) u×ˢball (b:ℂ) u from
      ⟨ball_subset_ball (min_le_left _ _) hz,ball_subset_ball (min_le_left _ _) hw⟩))
  have orig {x y : ℝ} (hx : dist x a<r) (hy : dist y b<r) : f (x,y)=g (x,y) :=
    hV ((ball_prod_same a b v) ▸ (show (x,y)∈ball a v×ˢball b v from
      ⟨hx.trans_le (min_le_right _ _),hy.trans_le (min_le_right _ _)⟩))
  have hy {y : ℝ} (h : dist y b<r) : (y:ℂ)∈ball (b:ℂ) r := by simpa only [mem_ball,Complex.isometry_ofReal.dist_eq] using h
  have F:=slices_on_bidisk hf (show ball (a:ℂ) r×ˢball (b:ℂ) r⊆D from fun _ hp=>sub hp.1 hp.2)
  have G:=slices_on_bidisk hg (show ball (a:ℂ) r×ˢball (b:ℂ) r⊆D from fun _ hp=>sub hp.1 hp.2)
  have first {y : ℝ} (h : dist y b<r) : EqOn (fun z=>f (z,y)) (fun z=>g (z,y)) (ball (a:ℂ) r) := by
    apply real_disk_identity hr
    · exact F.1 y (hy h)
    · exact G.1 y (hy h)
    · intro x h';exact orig h' h
  have both {z : ℂ} (hz : z∈ball (a:ℂ) r) : EqOn (fun w=>f (z,w)) (fun w=>g (z,w)) (ball (b:ℂ) r) := by
    apply real_disk_identity hr
    · exact F.2 z hz
    · exact G.2 z hz
    · intro y hh;exact first hh hz
  apply bidisk_propagation hD hc hf hg hp
  filter_upwards [(isOpen_ball.prod isOpen_ball).mem_nhds
    (show ((a:ℂ),(b:ℂ))∈ball (a:ℂ) r×ˢball (b:ℂ) r from ⟨mem_ball_self hr,mem_ball_self hr⟩)] with p hp
  exact both hp.1 hp.2

end LinIsing.UISDC.RealLattice
