import IsingCommon.UISDCEqualProfiles
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic

/-! The bounded physical high-temperature lens maps both openly and
relatively closedly into the unit disk, so the central-strip inverse is
defined and holomorphic on the entire disk. -/
noncomputable section
namespace LinIsing.UISDC.EqualRatio
open Set Filter Metric Targets Lines
open scoped Topology

private abbrev H := sliceRegion .high 1

theorem closure_lens_compact : IsCompact (closure H) := by
  apply isCompact_iff_isClosed_bounded.mpr ⟨isClosed_closure,?_⟩
  rw [Metric.isBounded_iff_subset_closedBall (0:ℂ)]
  refine ⟨Real.arsinh 1 + Real.pi/2,?_⟩
  intro t ht
  obtain ⟨hi,hr⟩ := high_profile_closed_bounds one_pos ht
  simp only [height,max_self,mul_one] at hi
  rw [(equal_profiles t.im).1] at hr
  rw [mem_closedBall,dist_zero_right]
  exact (Complex.norm_le_abs_re_add_abs_im t).trans
    (add_le_add (hr.trans (Real.arsinh_le_arsinh.mpr (Real.cos_le_one _))) hi)

theorem high_image_open : IsOpen (Complex.sinh '' H) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨t,ht,rfl⟩
  have hd := (Complex.hasStrictDerivAt_sinh t).map_nhds_eq
    (cosh_ne_of_norm_sinh_ne (((norm_domains t).1.mp ht).2.ne))
  rw [←hd]
  exact Filter.image_mem_map ((high_region_open one_pos).mem_nhds ht)

theorem lens_onto_disk : SurjOn Complex.sinh H disk := by
  let W := Complex.sinh '' closure H
  have hc : IsClosed W := (closure_lens_compact.image Complex.continuous_sinh).isClosed
  have hcover : disk⊆Complex.sinh '' H ∪ Wᶜ := by
    intro s hs
    by_cases h : s∈W
    · obtain ⟨t,ht,rfl⟩ := h
      by_cases hi : t∈H
      · exact Or.inl ⟨t,hi,rfl⟩
      · have hf : t∈frontier H := by rw [(high_region_open one_pos).frontier_eq];exact ⟨ht,hi⟩
        exact False.elim ((show ‖Complex.sinh t‖<1 from hs).ne (high_frontier_norm hf))
    · exact Or.inr h
  have hdis : Disjoint (Complex.sinh '' H) Wᶜ :=
    disjoint_compl_right.mono_left (image_mono subset_closure)
  have hz : (0:ℂ)∈H := (equal_regions 0).1.mpr (by simp [Real.pi_pos])
  have hD : IsPreconnected disk := by
    rw [show disk=ball (0:ℂ) 1 from Set.ext fun x=>by simp [disk]]
    exact (convex_ball (0:ℂ) 1).isPreconnected
  exact hD.subset_left_of_subset_union high_image_open hc.isOpen_compl hdis hcover
    ⟨0,(by simp [disk]),0,hz,Complex.sinh_zero⟩

theorem high_biholomorphism :
    BijOn Complex.sinh H disk ∧ AnalyticOnNhd ℂ Complex.sinh H ∧
    ∃ inv : ℂ→ℂ, AnalyticOnNhd ℂ inv disk ∧ MapsTo inv disk H ∧
      LeftInvOn inv Complex.sinh H ∧ RightInvOn inv Complex.sinh disk := by
  have hbij : BijOn Complex.sinh H disk :=
    ⟨fun t ht=>((norm_domains t).1.mp ht).2,sinh_inj_on_high,lens_onto_disk⟩
  let g := Function.invFunOn Complex.sinh H
  obtain ⟨hL,hR⟩ := hbij.invOn_invFunOn
  refine ⟨hbij,fun _ _=>Complex.analyticAt_sinh,g,?_,hbij.surjOn.mapsTo_invFunOn,hL,hR⟩
  intro s hs
  obtain ⟨t,ht,rfl⟩ := hbij.surjOn hs
  have hg : AnalyticAt ℂ (g ∘ Complex.sinh) t := by
    apply (analyticAt_id (𝕜:=ℂ) (z:=t)).congr
    filter_upwards [(high_region_open one_pos).mem_nhds ht] with x hx
    exact (hL hx).symm
  apply (analyticAt_comp_iff_of_deriv_ne_zero Complex.analyticAt_sinh ?_).mp hg
  rw [Complex.deriv_sinh]
  exact cosh_ne_of_norm_sinh_ne (((norm_domains t).1.mp ht).2.ne)

end LinIsing.UISDC.EqualRatio
