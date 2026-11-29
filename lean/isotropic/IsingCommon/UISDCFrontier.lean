import IsingCommon.UISDCEndpoint
import Mathlib.Topology.Maps.Proper.Basic

/-! Projection of the actual compact representing square, perturbation of
interior coordinates, and moving a rank-deficient representation to an edge
of the square, as at 351–359 of the fixed manuscript. -/
noncomputable section
namespace LinIsing.UISDC.Frontier
open Set Filter
open scoped Topology

theorem S_continuous : Continuous S := by unfold S z; fun_prop
theorem T_continuous : Continuous T := by unfold T w; fun_prop
theorem A_continuous : Continuous A := by unfold A z w; fun_prop

private abbrev Interval := ↥(Icc (-1:ℝ) 1)

theorem spectrum_isClosed : IsClosed spectrum := by
  let Z : Set (Coupling × (Interval × Interval)) :=
    {x | A x.1 = S x.1 * ((x.2.1 : ℝ) : ℂ) + T x.1 * ((x.2.2 : ℝ) : ℂ)}
  have hc : IsClosed Z := by
    apply isClosed_eq (A_continuous.comp continuous_fst)
    apply Continuous.add
    · exact (S_continuous.comp continuous_fst).mul
        (Complex.continuous_ofReal.comp (continuous_subtype_val.comp (continuous_fst.comp continuous_snd)))
    · exact (T_continuous.comp continuous_fst).mul
        (Complex.continuous_ofReal.comp (continuous_subtype_val.comp (continuous_snd.comp continuous_snd)))
  have he : Prod.fst '' Z = spectrum := by
    ext K
    constructor
    · rintro ⟨⟨K,ab⟩,h,rfl⟩
      exact ⟨ab.1,ab.1.2,ab.2,ab.2.2,h⟩
    · rintro ⟨a,ha,b,hb,h⟩
      exact ⟨(K, (⟨a,ha⟩,⟨b,hb⟩)), h, rfl⟩
  exact he ▸ isClosedMap_fst_of_compactSpace Z hc

def ratioB (K : Coupling) := T K / S K
def ratioC (K : Coupling) := A K / S K
def inverseB (K : Coupling) := (ratioC K).im/(ratioB K).im
def inverseA (K : Coupling) := (ratioC K).re - (ratioB K).re*inverseB K

private theorem inverse_unique {K : Coupling} (hs : S K ≠ 0) (hi : (ratioB K).im ≠ 0)
    {a b : ℝ} (h : A K = S K*(a:ℂ)+T K*(b:ℂ)) :
    inverseA K = a ∧ inverseB K = b := by
  have he : ratioC K = (a:ℂ)+ratioB K*(b:ℂ) := by
    unfold ratioC ratioB
    field_simp
    linear_combination h
  have hbre := congrArg Complex.re he
  have hbim := congrArg Complex.im he
  simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    mul_zero,sub_zero] at hbre
  simp only [Complex.add_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    mul_zero,zero_add] at hbim
  have hb : inverseB K = b := by unfold inverseB; rw [hbim]; field_simp
  rw [inverseA,hb]
  exact ⟨by linarith,rfl⟩

private theorem inverse_represents {K : Coupling} (hs : S K ≠ 0) (hi : (ratioB K).im ≠ 0) :
    A K = S K*(inverseA K : ℂ)+T K*(inverseB K : ℂ) := by
  have he : ratioC K = (inverseA K:ℂ)+ratioB K*(inverseB K:ℂ) := by
    apply Complex.ext
    · simp [inverseA]
    · simp [inverseB]
      field_simp
  change A K/S K = _ at he
  unfold ratioB at he
  field_simp at he
  linear_combination he

theorem rank_two_interior {K : Coupling} (hs : S K ≠ 0) (hi : (ratioB K).im ≠ 0)
    {a b : ℝ} (ha : a ∈ Ioo (-1) 1) (hb : b ∈ Ioo (-1) 1)
    (he : A K=S K*(a:ℂ)+T K*(b:ℂ)) : K ∈ interior spectrum := by
  have hs' := S_continuous.continuousAt (x:=K)
  have hB := T_continuous.continuousAt.div hs' hs
  have hC := A_continuous.continuousAt.div hs' hs
  have hBr : ContinuousAt ratioB K := hB
  have hCr : ContinuousAt ratioC K := hC
  have hbcont : ContinuousAt inverseB K :=
    (Complex.continuous_im.continuousAt.comp hCr).div (Complex.continuous_im.continuousAt.comp hBr) hi
  have hacont : ContinuousAt inverseA K :=
    (Complex.continuous_re.continuousAt.comp hCr).sub ((Complex.continuous_re.continuousAt.comp hBr).mul hbcont)
  have ⟨ha',hb'⟩ := inverse_unique hs hi he
  rw [←ha'] at ha
  rw [←hb'] at hb
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [hs'.eventually_ne hs, (Complex.continuous_im.continuousAt.comp hBr).eventually_ne hi,
    hacont.eventually (Ioo_mem_nhds ha.1 ha.2), hbcont.eventually (Ioo_mem_nhds hb.1 hb.2)] with L hS hI hA hB'
  exact ⟨inverseA L,⟨hA.1.le,hA.2.le⟩,inverseB L,⟨hB'.1.le,hB'.2.le⟩,inverse_represents hS hI⟩

private theorem slide_to_edge {a b u v : ℝ} (ha : a ∈ Icc (-1) 1) (hb : b ∈ Icc (-1) 1)
    (hdir : u ≠ 0 ∨ v ≠ 0) : ∃ t : ℝ, a+t*u ∈ Icc (-1) 1 ∧ b+t*v ∈ Icc (-1) 1 ∧
      (|a+t*u|=1 ∨ |b+t*v|=1) := by
  let m := fun t : ℝ => max |a+t*u| |b+t*v|
  have h0 : m 0 ≤ 1 := by simpa [m] using max_le (abs_le.mpr ha) (abs_le.mpr hb)
  obtain ⟨s,hs⟩ : ∃ s : ℝ, 1 ≤ m s := by
    rcases hdir with h | h
    · refine ⟨(2-a)/u,?_⟩
      have he : a+(2-a)/u*u=2 := by field_simp; ring
      apply le_trans _ (le_max_left _ _)
      rw [he]; norm_num
    · refine ⟨(2-b)/v,?_⟩
      have he : b+(2-b)/v*v=2 := by field_simp; ring
      apply le_trans _ (le_max_right _ _)
      rw [he]; norm_num
  have hf : Continuous (fun t : ℝ => m (t*s)) := by dsimp [m]; fun_prop
  obtain ⟨t,_,ht⟩ := intermediate_value_Icc (zero_le_one' ℝ) hf.continuousOn
    (show 1 ∈ Icc (m (0*s)) (m (1*s)) by simpa using And.intro h0 hs)
  change max |a+t*s*u| |b+t*s*v| = 1 at ht
  have hl := (le_max_left |a+t*s*u| |b+t*s*v|).trans_eq ht
  have hr := (le_max_right |a+t*s*u| |b+t*s*v|).trans_eq ht
  refine ⟨t*s,abs_le.mp hl,abs_le.mp hr,?_⟩
  rcases le_total |a+t*s*u| |b+t*s*v| with h | h
  · exact Or.inr ((max_eq_right h).symm.trans ht)
  · exact Or.inl ((max_eq_left h).symm.trans ht)

private theorem signed_of_abs {x : ℝ} (h : |x|=1) : x=1 ∨ x= -1 := by
  rcases le_total 0 x with hx | hx
  · exact Or.inl (by simpa only [abs_of_nonneg hx] using h)
  · exact Or.inr (by rw [abs_of_nonpos hx] at h; linarith)

private theorem edge_factor {K : Coupling} {a b : ℝ} (ha : a ∈ Icc (-1) 1)
    (hb : b ∈ Icc (-1) 1) (h : A K = S K*(a:ℂ)+T K*(b:ℂ)) (he : |a|=1 ∨ |b|=1) :
    F₁ K*F₂ K=0 := by
  apply (Endpoint.full_endpoint_equivalence K).2
  rcases he with he | he
  · right; refine ⟨b,hb,?_⟩
    rcases signed_of_abs he with rfl | rfl
    · exact Or.inl (by simpa [add_comm] using h)
    · exact Or.inr (by simpa [sub_eq_add_neg,add_comm] using h)
  · left; refine ⟨a,ha,?_⟩
    rcases signed_of_abs he with rfl | rfl
    · exact Or.inl (by simpa using h)
    · exact Or.inr (by simpa [sub_eq_add_neg] using h)

/-- On a rank-deficient fiber a nonzero real kernel direction carries the
given interior representation to the boundary of the compact square. -/
theorem rank_deficient_endpoint {K : Coupling} {a b : ℝ} (ha : a ∈ Icc (-1) 1)
    (hb : b ∈ Icc (-1) 1) (he : A K=S K*(a:ℂ)+T K*(b:ℂ))
    (hr : S K=0 ∨ (ratioB K).im=0) : F₁ K*F₂ K=0 := by
  by_cases hs : S K=0
  · exact edge_factor (a:=1) ⟨by norm_num,by norm_num⟩ hb (by simpa [hs] using he) (by simp)
  have him := hr.resolve_left hs
  have hrepr : ((ratioB K).re : ℂ) = ratioB K := Complex.ext (by simp) (by simpa using him.symm)
  obtain ⟨t,ha',hb',hp⟩ := slide_to_edge (u := -(ratioB K).re) (v := 1) ha hb (Or.inr one_ne_zero)
  refine edge_factor ha' hb' ?_ hp
  push_cast
  rw [hrepr,ratioB]
  field_simp
  linear_combination he

theorem frontier_endpoint {K : Coupling} (h : K ∈ frontier spectrum) : F₁ K*F₂ K=0 := by
  obtain ⟨a,ha,b,hb,he⟩ := spectrum_isClosed.closure_eq ▸ h.1
  by_cases hr : S K=0 ∨ (ratioB K).im=0
  · exact rank_deficient_endpoint ha hb he hr
  push Not at hr
  by_contra hne
  have haa : |a| < 1 := lt_of_le_of_ne (abs_le.mpr ha) (fun e => hne (edge_factor ha hb he (Or.inl e)))
  have hbb : |b| < 1 := lt_of_le_of_ne (abs_le.mpr hb) (fun e => hne (edge_factor ha hb he (Or.inr e)))
  exact h.2 (rank_two_interior hr.1 hr.2 (abs_lt.mp haa) (abs_lt.mp hbb) he)

end LinIsing.UISDC.Frontier
