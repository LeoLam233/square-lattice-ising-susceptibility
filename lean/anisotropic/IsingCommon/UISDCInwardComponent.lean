import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Tactic.Linarith

/-! The component argument of lines 845–871. A single interior ball
and the paths of the actual deformation connect every domain point
sufficiently close to the frontier point, including at corners. -/
noncomputable section
namespace LinIsing.UISDC.Components
open Set Filter Metric
open scoped Topology

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

def sameInteriorComponent (D : Set X) : Prop :=
  ∀ p∈frontier D,∀ U∈𝓝 p,∃ V : Set X,IsOpen V ∧ p∈V ∧ V⊆U ∧
    (∃ q∈D∩U,D∩V⊆connectedComponentIn (D∩U) q) ∧
    ∀ w∈D∩U,p∈closure (connectedComponentIn (D∩U) w) → D∩V⊆connectedComponentIn (D∩U) w

theorem inward_component {D : Set X} (hD : IsOpen D) (H : ℝ×X→X) (hH : Continuous H)
    (hid : ∀ x,H (0,x)=x) (hin : ∀ t∈Ioo (0:ℝ) 1,∀ x∈closure D,H (t,x)∈D) : sameInteriorComponent D := by
  intro p hp U hU
  obtain ⟨u,hu,huU⟩ := Metric.mem_nhds_iff.mp hU
  let W := ball p u
  have hW : W∈𝓝 p := ball_mem_nhds _ hu
  have hnear : H ⁻¹' W∈𝓝 (0,p) := hH.continuousAt.preimage_mem_nhds (by rw [hid];exact hW)
  obtain ⟨r,hr,hrW⟩ := Metric.mem_nhds_iff.mp hnear
  let t := min (r/2) (1/2)
  have ht : 0<t := lt_min (half_pos hr) (by norm_num)
  have ht₁ : t<1 := (min_le_right _ _).trans_lt (by norm_num)
  have htr : t<r := (min_le_left _ _).trans_lt (half_lt_self hr)
  have hactive (v : ℝ) (hv : v∈Icc 0 t) {x : X} (hx : x∈ball p r) : H (v,x)∈W := by
    apply hrW
    rw [mem_ball,Prod.dist_eq,max_lt_iff]
    exact ⟨by simpa [Real.dist_eq,abs_of_nonneg hv.1] using hv.2.trans_lt htr,hx⟩
  let q := H (t,p)
  have hqD : q∈D := hin t ⟨ht,ht₁⟩ p (frontier_subset_closure hp)
  have hqW : q∈W := hactive t ⟨ht.le,le_rfl⟩ (mem_ball_self hr)
  obtain ⟨s,hs,hsDW⟩ := Metric.isOpen_iff.mp (hD.inter isOpen_ball) q ⟨hqD,hqW⟩
  let B := ball q s
  have hBU : B⊆D∩U := fun y hy=>⟨(hsDW hy).1,huU (hsDW hy).2⟩
  have hqC : q∈B := mem_ball_self hs
  let V := (W∩ball p r)∩(fun x=>H (t,x)) ⁻¹' B
  have ho : IsOpen V := (isOpen_ball.inter isOpen_ball).inter (isOpen_ball.preimage (hH.comp (continuous_const.prodMk continuous_id)))
  have hpV : p∈V := ⟨⟨mem_ball_self hu,mem_ball_self hr⟩,hqC⟩
  have hsub : D∩V⊆connectedComponentIn (D∩U) q := by
    rintro y ⟨hyD,hyV⟩
    let arc := (fun v=>H (v,y)) '' Icc 0 t
    have ha : IsPreconnected arc := isPreconnected_Icc.image _ (hH.comp (continuous_id.prodMk continuous_const)).continuousOn
    have haU : arc⊆D∩U := by
      rintro _ ⟨v,hv,rfl⟩
      refine ⟨?_,huU (hactive v hv hyV.1.2)⟩
      rcases eq_or_lt_of_le hv.1 with h|h
      · simpa [←h,hid] using hyD
      · exact hin v ⟨h,hv.2.trans_lt ht₁⟩ y (subset_closure hyD)
    have haEnd : H (t,y)∈arc := ⟨t,⟨ht.le,le_rfl⟩,rfl⟩
    have haStart : y∈arc := ⟨0,⟨le_rfl,ht.le⟩,hid y⟩
    have hpath := ha.subset_connectedComponentIn haEnd haU haStart
    have he := (convex_ball q s).isPreconnected.subset_connectedComponentIn hqC hBU hyV.2
    rwa [←connectedComponentIn_eq he] at hpath
  refine ⟨V,ho,hpV,fun y hy=>huU hy.1.1,⟨q,hBU hqC,hsub⟩,?_⟩
  intro w _ hw
  obtain ⟨z,hzV,hzC⟩ := mem_closure_iff.mp hw V ho hpV
  have hzq := hsub ⟨(connectedComponentIn_subset _ _ hzC).1,hzV⟩
  have he := (connectedComponentIn_eq hzC).trans (connectedComponentIn_eq hzq).symm
  simpa only [he] using hsub

end LinIsing.UISDC.Components
