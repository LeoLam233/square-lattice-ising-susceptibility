import IsingCommon.UISDCLocalGaussianBranch
import IsingCommon.UISDCLocalCollarTargets

/-! Compact physical branch for both orientations of an unsquared
noncollinear edge, with independently complex angles. -/
noncomputable section
namespace LinIsing.UISDC.Noncollinear
open Set Complex Metric Filter Negative
open scoped Topology

def endpoint (negative : Bool) : ℝ := if negative then -1 else 1

def W (negative : Bool) (h B q : ℂ) : ℂ :=
  h+B*((endpoint negative:ℂ)-Complex.cos q)

def rho (negative : Bool) (h B q : ℂ) : ℂ := ISO.upperRoot (W negative h B q)

theorem central_root {b : ℝ} (hb : b∈Ioo (-1:ℝ) 1) (neg : Bool)
    {B : ℂ} (hB : 0<endpoint neg*B.im) (q : ℝ) :
    AnalyticAt ℂ arcoshLift (W neg b B q) ∧ (rho neg b B q).im<0 ∧ ‖rho neg b B q‖≤1 := by
  have he : W neg b B q=(b:ℂ)+B*((endpoint neg-Real.cos q:ℝ):ℂ) := by
    simp only [W,ofReal_sub,ofReal_cos]
  by_cases h : Real.cos q=endpoint neg
  · have hW : W neg b B q=(b:ℂ) := by rw [he,h,sub_self,ofReal_zero,mul_zero,add_zero]
    let φ := Real.arccos b
    have hp : 0<φ := Real.arccos_pos.mpr hb.2
    have hπ : φ<Real.pi := Real.arccos_lt_pi.mpr hb.1
    have hv : Real.cos φ=b := Real.cos_arccos hb.1.le hb.2.le
    unfold rho
    rw [hW,←hv,ISO.upperRoot_im_at_angle hp hπ,ISO.upperRoot_at_angle_exp hp hπ]
    exact ⟨arcoshLift_analytic_at_angle hp hπ,neg_lt_zero.mpr (Real.sin_pos_of_pos_of_lt_pi hp hπ),
      by rw [Complex.norm_exp,Complex.neg_re,Complex.mul_re,Complex.I_re,Complex.I_im,ofReal_im,zero_mul,mul_zero,sub_zero,neg_zero,Real.exp_zero]⟩
  · have hi : 0<(W neg b B q).im := by
      rw [he,Complex.add_im,ofReal_im,Complex.mul_im,ofReal_im,ofReal_re,mul_zero,zero_add,zero_add]
      cases neg with
      | false =>
        simp only [endpoint,ite_false,Bool.false_eq_true,one_mul] at hB h ⊢
        exact mul_pos hB (sub_pos.mpr (lt_of_le_of_ne (Real.cos_le_one _) h))
      | true =>
        simp only [endpoint,ite_true,neg_one_mul] at hB h ⊢
        exact mul_pos_of_neg_of_neg (neg_pos.mp hB) (sub_neg.mpr (lt_of_le_of_ne (Real.neg_one_le_cos _) (Ne.symm h)))
    have hu := physical_upper_root hi
    exact ⟨hu.2.2.2,hu.1,hu.2.1.le⟩

abbrev Coordinates := ℂ × (ℂ × ℂ)

def base (neg : Bool) (a b β M : ℝ) : Set Coordinates :=
  (Complex.ofReal '' Icc a b) ×ˢ
    ((closedBall (0:ℂ) M ∩ {B : ℂ | β≤endpoint neg*B.im}) ×ˢ
      (Complex.ofReal '' Icc (-Real.pi) Real.pi))

theorem compact_base (neg : Bool) (a b β M : ℝ) : IsCompact (base neg a b β M) :=
  (isCompact_Icc.image Complex.continuous_ofReal).prod
    (((isCompact_closedBall _ _).inter_right (isClosed_le continuous_const (continuous_const.mul Complex.continuous_im))).prod
        (isCompact_Icc.image Complex.continuous_ofReal))

theorem compact_root_neighborhood (neg : Bool) {a b β M : ℝ} (ha : -1<a) (hb : b<1) (hβ : 0<β) :
    ∃ r>0,∃ d>0,∃ C>0,∀ x∈cthickening r (base neg a b β M),
      AnalyticAt ℂ arcoshLift (W neg x.1 x.2.1 x.2.2) ∧
      (rho neg x.1 x.2.1 x.2.2).im≤ -d ∧ ‖rho neg x.1 x.2.1 x.2.2‖≤C := by
  let S := base neg a b β M
  let V : Coordinates→ℂ := fun x=>W neg x.1 x.2.1 x.2.2
  let u := fun x : Coordinates=>rho neg x.1 x.2.1 x.2.2
  let U := {x : Coordinates | AnalyticAt ℂ arcoshLift (V x) ∧ (u x).im<0}
  have hV : Continuous V := by unfold V W;fun_prop
  have hu {x} (h : AnalyticAt ℂ arcoshLift (V x)) : ContinuousAt u x := by
    change ContinuousAt (fun x => ISO.upperRoot (V x)) x
    simp_rw [←exp_neg_arcoshLift]
    exact Complex.continuous_exp.continuousAt.comp ((h.continuousAt.comp hV.continuousAt).neg)
  have ho : IsOpen U := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    exact (hV.continuousAt.tendsto.eventually hx.1.eventually_analyticAt).and
      ((Complex.continuous_im.continuousAt.comp (hu hx.1)).eventually_lt continuousAt_const hx.2)
  have hsub : S⊆U := by
    rintro ⟨h,B,q⟩ ⟨⟨b₀,hb₀,rfl⟩,hB,⟨q₀,_,rfl⟩⟩
    have hs := central_root ⟨ha.trans_le hb₀.1,hb₀.2.trans_lt hb⟩ neg (hβ.trans_le hB.2) q₀
    exact ⟨hs.1,hs.2.1⟩
  have hS := compact_base neg a b β M
  obtain ⟨r₁,hr₁,h₁⟩ := hS.exists_cthickening_subset_open ho hsub
  obtain ⟨r₂,hr₂,h₂⟩ := hS.exists_isCompact_cthickening
  let r := min r₁ r₂
  let K := cthickening r S
  have hKU : K⊆U := (cthickening_mono (min_le_left _ _) S).trans h₁
  have hK : IsCompact K := h₂.of_isClosed_subset isClosed_cthickening (cthickening_mono (min_le_right _ _) S)
  have huc : ContinuousOn u K := fun x hx=>(hu (hKU hx).1).continuousWithinAt
  obtain ⟨A,hA⟩ := hK.bddAbove_image huc.norm
  have hi : ContinuousOn (fun x=>(-(u x).im)⁻¹) K :=
    (Complex.continuous_im.comp_continuousOn huc).neg.inv₀ (fun x hx=>(neg_pos.mpr (hKU hx).2).ne')
  obtain ⟨H,hH⟩ := hK.bddAbove_image hi
  let D := max 1 H
  have hD : 0<D := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨r,lt_min hr₁ hr₂,1/D,one_div_pos.mpr hD,max 1 A,zero_lt_one.trans_le (le_max_left _ _),?_⟩
  intro x hx
  have hn : 0< -(u x).im := neg_pos.mpr (hKU hx).2
  have he : 1/(-(u x).im)≤D := by rw [one_div];exact (hH ⟨x,hx,rfl⟩).trans (le_max_right _ _)
  have h := (div_le_iff₀ hn).mp he
  have h' : 1/D≤ -(u x).im := (div_le_iff₀ hD).mpr (by linarith only [h,mul_comm D (-(u x).im)])
  exact ⟨(hKU hx).1,by change (u x).im≤ -(1/D);linarith only [h'],(hA ⟨x,hx,rfl⟩).trans (le_max_right _ _)⟩

end LinIsing.UISDC.Noncollinear
