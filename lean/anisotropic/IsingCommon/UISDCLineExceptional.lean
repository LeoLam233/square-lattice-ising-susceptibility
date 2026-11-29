import IsingCommon.UISDCLineRegular

/-! The exceptional set on each actual prescribed phase boundary is locally
finite in the physical temperature plane. Regular points are dense even at
the tips, by approximating through the interior height interval. -/
noncomputable section
namespace LinIsing.UISDC.Lines
open Set Filter Metric Targets RegularFace
open scoped Topology

def regularLinePoints (phase : Phase) (r : ℝ) : Set ℂ :=
  frontier (sliceRegion phase r) ∩ {t | regularPoint (slice r t)}

theorem signed_high_graph {r : ℝ} (hr : 0<r) {t : ℂ}
    (ht : t∈frontier (sliceRegion .high r)) :
    |t.im|≤height r ∧ ∃ s : ℝ, (s=1 ∨ s= -1) ∧ highBoundaryPoint r s t.im=t := by
  obtain ⟨hb,ha⟩ := (high_slice_frontier hr t).mp ht
  refine ⟨hb,?_⟩
  rcases le_total 0 t.re with h|h
  · refine ⟨1,Or.inl rfl,?_⟩
    apply Complex.ext <;> simp [highBoundaryPoint,←ha,abs_of_nonneg h]
  · refine ⟨-1,Or.inr rfl,?_⟩
    apply Complex.ext <;> simp [highBoundaryPoint,←ha,abs_of_nonpos h]

theorem exceptional_locally_finite {r : ℝ} (hr : 0<r) (hd : r≠1) (phase : Phase) (t : ℂ) :
    ∃ V∈𝓝 t, (V∩(frontier (sliceRegion phase r) ∩ {u | ¬regularPoint (slice r u)})).Finite := by
  obtain ⟨U,hU,hf⟩ := locally_finite_contact_heights hr hd t.im
  let Q := (U∩{v : ℝ | contact r v=0}) ∪ {height r,-height r}
  have hQ : Q.Finite := hf.union ((finite_singleton (-height r)).insert (height r))
  refine ⟨Complex.im ⁻¹' U,Complex.continuous_im.continuousAt.preimage_mem_nhds hU,?_⟩
  apply (((hQ.image (highBoundaryPoint r 1)).union (hQ.image (highBoundaryPoint r (-1)))).union
    (hQ.image (lowBoundaryPoint r))).subset
  rintro u ⟨hu,hb,hn⟩
  have huQ : u.im∈Q := by
    by_cases hc : contact r u.im=0
    · exact Or.inl ⟨hu,hc⟩
    · have H : ¬(phase=.high → |u.im|≠height r) :=
        fun h=>hn (regular_off_contacts hr hb hc h)
      push Not at H
      have ht := H.2
      rcases abs_choice u.im with h|h
      · exact Or.inr (Or.inl (h.symm.trans ht))
      · exact Or.inr (Or.inr (by change u.im= -height r; linarith))
  cases phase with
  | high =>
    obtain ⟨_,s,hs,he⟩ := signed_high_graph hr hb
    rcases hs with rfl|rfl
    · exact Or.inl (Or.inl ⟨u.im,huQ,he⟩)
    · exact Or.inl (Or.inr ⟨u.im,huQ,he⟩)
  | low =>
    refine Or.inr ⟨u.im,huQ,?_⟩
    exact Complex.ext ((low_slice_frontier hr u).mp hb).symm rfl

theorem contact_complement_dense {r : ℝ} (hr : 0<r) (hd : r≠1) :
    Dense {b : ℝ | contact r b≠0} := by
  intro b
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hb : ∀ᶠ x in 𝓝[≠] b,x∈ball b ε := nhdsWithin_le_nhds (ball_mem_nhds b hε)
  obtain ⟨x,hx,hc⟩ := (hb.and (locally_isolated_contacts hr hd b)).exists
  exact ⟨x,hc,by simpa only [mem_ball,dist_comm] using hx⟩

theorem regular_line_dense {r : ℝ} (hr : 0<r) (hd : r≠1) (phase : Phase) :
    frontier (sliceRegion phase r) ⊆ closure (regularLinePoints phase r) := by
  let G := {b : ℝ | contact r b≠0}
  have hdG : Dense G := contact_complement_dense hr hd
  intro t ht
  cases phase with
  | high =>
    obtain ⟨hb,s,hs,he⟩ := signed_high_graph hr ht
    have hs' : |s|=1 := by rcases hs with rfl|rfl <;> norm_num
    have hh : 0<height r := by unfold height;positivity
    have cf : Continuous (highBoundaryPoint r s) :=
      Complex.equivRealProdCLM.symm.continuous.comp
        ((continuous_const.mul (profiles_continuous hr).1).prodMk continuous_id)
    have hm : MapsTo (highBoundaryPoint r s) (Ioo (-height r) (height r)∩G)
        (regularLinePoints .high r) := by
      rintro b ⟨hb,hc⟩
      have hi := abs_lt.mpr hb
      have hf := high_graph_frontier_interior hr hi hs'
      exact ⟨hf,regular_off_contacts hr hf hc (fun _=>hi.ne)⟩
    have hcl := closure_minimal (hdG.open_subset_closure_inter (isOpen_Ioo (a:= -height r) (b:=height r))) isClosed_closure
    apply he ▸ hm.closure cf (hcl ?_)
    rw [closure_Ioo (by linarith : -height r≠height r)]
    exact abs_le.mp hb
  | low =>
    have cf : Continuous (lowBoundaryPoint r) :=
      Complex.equivRealProdCLM.symm.continuous.comp
        ((profiles_continuous hr).2.prodMk continuous_id)
    have hm : MapsTo (lowBoundaryPoint r) G (regularLinePoints .low r) := by
      intro b hc
      have hf := (low_slice_frontier hr (lowBoundaryPoint r b)).mpr rfl
      exact ⟨hf,regular_off_contacts hr hf hc (by simp)⟩
    have he : lowBoundaryPoint r t.im=t := Complex.ext ((low_slice_frontier hr t).mp ht).symm rfl
    exact he ▸ hm.closure cf (hdG t.im)

end LinIsing.UISDC.Lines
