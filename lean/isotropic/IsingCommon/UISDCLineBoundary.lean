import IsingCommon.UISDCLineTopology
import Mathlib.Analysis.Complex.ReImTopology

/-! The full boundary of either prescribed phase is the indicated profile
graph, including the two ends of the high-temperature component. -/
noncomputable section
namespace LinIsing.UISDC.Lines
open Set Filter Function Targets Real
open scoped Topology

def highBoundaryPoint (r s b : ℝ) : ℂ := ⟨s*highProfile r b,b⟩
def lowBoundaryPoint (r b : ℝ) : ℂ := ⟨lowProfile r b,b⟩

theorem high_region_open {r : ℝ} (hr : 0<r) : IsOpen (sliceRegion .high r) :=
  (isOpen_lt Complex.continuous_im.abs continuous_const).inter
    (isOpen_lt Complex.continuous_re.abs ((profiles_continuous hr).1.comp Complex.continuous_im))

theorem high_profile_closed_bounds {r : ℝ} (hr : 0<r) {t : ℂ}
    (ht : t∈closure (sliceRegion .high r)) :
    |t.im|≤height r ∧ |t.re|≤highProfile r t.im := by
  apply closure_minimal (t:={x : ℂ | |x.im|≤height r} ∩ {x | |x.re|≤highProfile r x.im}) ?_
    ((isClosed_le Complex.continuous_im.abs continuous_const).inter
    (isClosed_le Complex.continuous_re.abs ((profiles_continuous hr).1.comp Complex.continuous_im))) ht
  intro u hu
  exact ⟨hu.1.le,hu.2.le⟩

theorem high_profile_frontier_necessary {r : ℝ} (hr : 0<r) {t : ℂ}
    (ht : t∈frontier (sliceRegion .high r)) :
    |t.im|≤height r ∧ |t.re|=highProfile r t.im := by
  rw [(high_region_open hr).frontier_eq] at ht
  obtain ⟨hb,ha⟩ := high_profile_closed_bounds hr ht.1
  refine ⟨hb,ha.antisymm ?_⟩
  by_contra hn
  have hlt := lt_of_not_ge hn
  by_cases hb' : |t.im|<height r
  · exact ht.2 ⟨hb',hlt⟩
  have he := le_antisymm hb (le_of_not_gt hb')
  have hh : t.im=height r ∨ t.im= -(height r) := by
    rcases abs_choice t.im with h|h
    · exact Or.inl (h.symm.trans he)
    · exact Or.inr (by linarith)
  rcases hh with hh|hh
  · rw [hh,(high_tips hr).1] at hlt
    exact (abs_nonneg _).not_gt hlt
  · rw [hh,(high_tips hr).2] at hlt
    exact (abs_nonneg _).not_gt hlt

theorem high_graph_frontier_interior {r : ℝ} (hr : 0<r) {b s : ℝ} (hb : |b|<height r)
    (hs : |s|=1) : highBoundaryPoint r s b∈frontier (sliceRegion .high r) := by
  let H := highProfile r b
  let f := fun u : ℝ => (⟨s*u*H,b⟩ : ℂ)
  have hp : 0<H := high_interior_positive hr hb
  have cf : Continuous f := by
    exact Complex.equivRealProdCLM.symm.continuous.comp (((continuous_const.mul continuous_id).mul continuous_const).prodMk continuous_const)
  have hm : MapsTo f (Ioo (0:ℝ) 1) (sliceRegion .high r) := by
    intro u hu
    refine ⟨hb,?_⟩
    change |s*u*H|<H
    rw [abs_mul,abs_mul,hs,one_mul,abs_of_pos hu.1,abs_of_pos hp]
    simpa only [one_mul] using mul_lt_mul_of_pos_right hu.2 hp
  have h₁ : (1:ℝ)∈closure (Ioo (0:ℝ) 1) := by rw [closure_Ioo (by norm_num : (0:ℝ)≠1)];simp
  have hcl := hm.closure cf h₁
  rw [(high_region_open hr).frontier_eq]
  refine ⟨?_,?_⟩
  · simpa [f,highBoundaryPoint,H] using hcl
  · intro hi
    have hl := hi.2
    change |s*H|<H at hl
    rw [abs_mul,hs,one_mul,abs_of_pos hp] at hl
    exact hl.false

theorem high_graph_frontier {r : ℝ} (hr : 0<r) {b s : ℝ} (hb : |b|≤height r)
    (hs : |s|=1) : highBoundaryPoint r s b∈frontier (sliceRegion .high r) := by
  have hh : 0<height r := by unfold height;positivity
  have cg : Continuous (highBoundaryPoint r s) := by
    have hH := (profiles_continuous hr).1
    exact Complex.equivRealProdCLM.symm.continuous.comp ((continuous_const.mul hH).prodMk continuous_id)
  have hm : MapsTo (highBoundaryPoint r s) (Ioo (-(height r)) (height r)) (frontier (sliceRegion .high r)) :=
    fun x hx=>high_graph_frontier_interior hr (abs_lt.mpr hx) hs
  have hbc : b∈closure (Ioo (-(height r)) (height r)) := by
    rw [closure_Ioo (by linarith : -height r≠height r)]
    exact abs_le.mp hb
  exact isClosed_frontier.closure_subset (hm.closure cg hbc)

theorem high_slice_frontier {r : ℝ} (hr : 0<r) (t : ℂ) :
    t∈frontier (sliceRegion .high r) ↔ |t.im|≤height r ∧ |t.re|=highProfile r t.im := by
  refine ⟨high_profile_frontier_necessary hr,?_⟩
  rintro ⟨hb,ha⟩
  rcases le_total 0 t.re with h|h
  · have he : highBoundaryPoint r 1 t.im=t := by
      apply Complex.ext <;> simp [highBoundaryPoint,←ha,abs_of_nonneg h]
    exact he ▸ high_graph_frontier hr hb (by norm_num : |(1:ℝ)|=1)
  · have he : highBoundaryPoint r (-1) t.im=t := by
      apply Complex.ext <;> simp [highBoundaryPoint,←ha,abs_of_nonpos h]
    exact he ▸ high_graph_frontier hr hb (by norm_num : |(-1:ℝ)|=1)

theorem low_slice_frontier {r : ℝ} (hr : 0<r) (t : ℂ) :
    t∈frontier (sliceRegion .low r) ↔ t.re=lowProfile r t.im := by
  have he : sliceRegion .low r=(profileSlide r hr) ⁻¹' {u : ℂ | 0<u.re} :=
    Set.ext fun u=>slide_mem hr u
  rw [he,←Homeomorph.preimage_frontier,Complex.frontier_setOfPred_lt_re]
  change (t-(lowProfile r t.im:ℝ)).re=0 ↔ t.re=lowProfile r t.im
  simp [sub_eq_zero]

end LinIsing.UISDC.Lines
