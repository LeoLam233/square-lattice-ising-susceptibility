import IsingCommon.UISDCManuscriptSlices
import IsingCommon.UISDCPhysicalEdgeSymmetry
import IsingCommon.UISDCUnequalCollarDisk

/-! Lines 718–755, 2796–2801. For each individual unequal positive
slope find a genuine upper-oriented transverse chart on that original
line, avoiding the finitely many lower-particle phases. -/
namespace LinIsing.UISDC.FixedJets
noncomputable section
open Set Filter Metric Complex RegularFace Targets Lines EdgeSymmetry
open scoped Topology ComplexConjugate

theorem frontier_nonempty {r : ℝ} (hr : 0<r) (phase : Phase) :
    (frontier (sliceRegion phase r)).Nonempty := by
  cases phase with
  | high =>
    refine ⟨_,high_graph_frontier_interior hr (b:=0) (s:=1) ?_ (by norm_num)⟩
    simp only [abs_zero]
    unfold height
    positivity
  | low => exact ⟨(lowProfile r 0:ℂ),(low_slice_frontier hr _).mpr (by simp)⟩

theorem orient_regular (sw : Bool) {K : Coupling} (h : regularPoint K) :
    regularPoint (orient sw K) := by
  cases sw with
  | false => exact h
  | true => exact ⟨h.2.1,h.1,h.2.2.symm⟩

theorem oriented_line_conj (r : ℝ) (sw : Bool) (t : ℂ) :
    orientedLine r sw (conj t)=reflect (orientedLine r sw t) := by
  cases sw <;> apply Prod.ext <;> simp [orientedLine,orient,slice,reflect,map_ofNat]

theorem reflect_frontier (phase : Phase) {K : Coupling} (h : K∈frontier (phaseDomain phase)) :
    reflect K∈frontier (phaseDomain phase) := by
  have hc : Continuous reflect := (continuous_conj.comp continuous_fst).prodMk
    (continuous_conj.comp continuous_snd)
  have he : reflect ⁻¹' phaseDomain phase=phaseDomain phase :=
    Set.ext (reflected_domain phase)
  exact hc.frontier_preimage_subset _ (he.symm ▸ h)

theorem reflect_represents {K : Coupling} {b e : ℝ} (h : represents K b e) :
    represents (reflect K) b e := by
  obtain ⟨hs,ht,ha,_⟩:=reflected_data K
  change A (reflect K)=_
  rw [ha,hs,ht,h]
  simp

theorem reflect_ratio (K : Coupling) : Frontier.ratioB (reflect K)=conj (Frontier.ratioB K) := by
  simp [Frontier.ratioB,(reflected_data K).1,(reflected_data K).2.1]

theorem upper_prescribed_edge {r : ℝ} (hr : 0<r) (hne : r≠1) (phase : Phase) (m : ℕ) :
    ∃ t : ℂ,∃ sw : Bool,∃ e b : ℝ,let K:=orientedLine r sw t
      |e|=1 ∧ b∈Ioo (-1:ℝ) 1 ∧ Collar.headAllowed m b ∧ represents K b e ∧
      K∈frontier (phaseDomain phase) ∧ S K≠0 ∧ T K≠0 ∧ p K^2≠1 ∧
      0<e*(Frontier.ratioB K).im := by
  obtain ⟨w,hw⟩:=frontier_nonempty hr phase
  obtain ⟨t,_,ht,sw,e,q,k,he,hmq,hq,_,hk,hk',hrep⟩:=mem_closure_iff_nhds.mp
    ((manuscript_prescribed_edges hr hne phase).2.2 m hw) univ univ_mem
  let b:=Real.cos (2*Real.pi*(k:ℝ)/q)
  let K:=orientedLine r sw t
  have hkp : 2*k<q := by have := hq.two_le;omega
  have ⟨h₀,hπ⟩:=Noncollinear.prime_angle_range hq.pos hk hkp
  have hb : b∈Ioo (-1:ℝ) 1 :=
    ⟨by simpa only [Real.cos_pi] using Real.cos_lt_cos_of_nonneg_of_le_pi h₀.le le_rfl hπ,
     by simpa only [Real.cos_zero] using Real.cos_lt_cos_of_nonneg_of_le_pi (le_rfl : (0:ℝ)≤0) hπ.le h₀⟩
  have hgood : Collar.headAllowed m b:=prime_head_allowed hq hmq hk hkp
  have hK : K∈frontier (phaseDomain phase) := by
    apply (orient_frontier sw phase _).mpr
    have C : Continuous (slice r):=continuous_iff_continuousAt.mpr fun u=>(slice_analytic r u).continuousAt
    exact C.frontier_preimage_subset _ ((Profiles.exact_pullbacks hr phase).symm ▸ ht.1)
  obtain ⟨hS,hT,harea,hp⟩:=structure_of_regular (orient_regular sw ht.2)
  have hB : (Frontier.ratioB K).im≠0 := by
    change (conj (S K)*T K).im≠0 at harea
    rw [physical_area K hS] at harea
    exact right_ne_zero_of_mul harea
  have hs : e≠0 := by rintro rfl;norm_num at he
  rcases lt_or_gt_of_ne (mul_ne_zero hs hB) with hneg|hpos
  · refine ⟨conj t,sw,e,b,he,hb,hgood,?_,?_,?_,?_,?_,?_⟩
    all_goals simp only [oriented_line_conj]
    · exact reflect_represents hrep
    · exact reflect_frontier phase hK
    · change S (reflect K)≠0
      rw [(reflected_data K).1]
      exact (map_ne_zero_iff _ (RingHom.injective _)).mpr hS
    · change T (reflect K)≠0
      rw [(reflected_data K).2.1]
      exact (map_ne_zero_iff _ (RingHom.injective _)).mpr hT
    · change p (reflect K)^2≠1
      rw [(reflected_data K).2.2.2,←map_pow]
      intro h
      exact hp ((RingHom.injective _) (h.trans (map_one _).symm))
    · rw [reflect_ratio,conj_im,mul_neg]
      exact neg_pos.mpr hneg
  · exact ⟨t,sw,e,b,he,hb,hgood,hrep,hK,hS,hT,hp,hpos⟩

end
end LinIsing.UISDC.FixedJets
