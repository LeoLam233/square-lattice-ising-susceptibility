import IsingCommon.UISDCEqualExteriorRoot
import Mathlib.Analysis.Complex.CoveringMap

/-! The physical low-temperature covering is the restriction of the
exponential by the outside-root biholomorphism. -/
noncomputable section
namespace LinIsing.UISDC.EqualRatio
open Set Function Targets Lines
open scoped Topology

def rootHomeomorphism : exterior ≃ₜ omegaRegion where
  toFun s := ⟨outsideRoot s,outside_biholomorphism.1.mapsTo s.2⟩
  invFun w := ⟨omegaValue w,w.2.2⟩
  left_inv s := Subtype.ext (outside_root_value s.2)
  right_inv w := Subtype.ext (outside_biholomorphism.2.2.2.2.2 w.2)
  continuous_toFun := (continuousOn_iff_continuous_domRestrict.mp outside_analytic.continuousOn).subtype_mk _
  continuous_invFun := (continuousOn_iff_continuous_domRestrict.mp outside_biholomorphism.2.2.1.continuousOn).subtype_mk _

theorem omega_exp (t : ℂ) : omegaValue (Complex.exp t)=Complex.sinh t := by
  simp only [omegaValue,Complex.sinh,Complex.exp_neg]

theorem exponential_preimage : Complex.exp ⁻¹' omegaRegion=sliceRegion .low 1 := by
  ext t
  change 1<‖Complex.exp t‖ ∧ 1<‖omegaValue (Complex.exp t)‖ ↔ _
  rw [Complex.norm_exp,Real.one_lt_exp_iff,omega_exp,(norm_domains t).2]

theorem polar_omega {ρ : ℝ} (hρ : 0<ρ) (b : ℝ) :
    (ρ:ℂ)*Complex.exp ((b:ℂ)*Complex.I)∈omegaRegion ↔
    Real.exp (Real.arsinh |Real.cos b|)<ρ := by
  let t : ℂ := (Real.log ρ:ℂ)+(b:ℂ)*Complex.I
  have et : Complex.exp t=(ρ:ℂ)*Complex.exp ((b:ℂ)*Complex.I) := by
    simp only [t,Complex.exp_add,←Complex.ofReal_exp,Real.exp_log hρ]
  rw [←et]
  change t∈Complex.exp ⁻¹' omegaRegion ↔ _
  rw [exponential_preimage,(equal_regions t).2]
  simp only [t,Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,Complex.mul_I_re,
    Complex.mul_I_im,neg_zero,zero_add,add_zero]
  exact (Real.lt_log_iff_exp_lt hρ).symm.symm

private abbrev L := sliceRegion .low 1

def lowCover (t : L) : exterior := ⟨Complex.sinh t,((norm_domains t).2.mp t.2).2⟩

theorem low_covering : IsCoveringMap lowCover := by
  have hsub : omegaRegion⊆({0}:Set ℂ)ᶜ := by
    intro w hw
    exact norm_pos_iff.mp (zero_lt_one.trans hw.1)
  have h := (Complex.isCoveringMapOn_exp.mono hsub).isCoveringMap_restrictPreimage
  let i := Homeomorph.setCongr exponential_preimage.symm
  have hc := (h.comp_homeomorph i).homeomorph_comp rootHomeomorphism.symm
  have he : rootHomeomorphism.symm ∘ (omegaRegion.restrictPreimage Complex.exp ∘ i) = lowCover := by
    funext t
    exact Subtype.ext (omega_exp t)
  rwa [he] at hc

theorem low_cover_surjective : Surjective lowCover := by
  rintro ⟨s,hs⟩
  let w := outsideRoot s
  have hw := outside_biholomorphism.1.mapsTo hs
  have hn : w≠0 := norm_pos_iff.mp (zero_lt_one.trans hw.1)
  have ht : Complex.log w∈L := by
    change Complex.log w∈sliceRegion .low 1
    rw [←exponential_preimage]
    change Complex.exp (Complex.log w) ∈ omegaRegion
    rwa [Complex.exp_log hn]
  refine ⟨⟨Complex.log w,ht⟩,Subtype.ext ?_⟩
  change Complex.sinh (Complex.log w)=s
  rw [←omega_exp,Complex.exp_log hn]
  exact outside_root_value hs

theorem exp_shift (k : ℤ) (t : ℂ) : Complex.exp (shift k t)=Complex.exp t := by
  apply Complex.exp_eq_exp_iff_exists_int.mpr
  exact ⟨k,by unfold shift;ring⟩

theorem shift_low (k : ℤ) {t : ℂ} (ht : t∈L) : shift k t∈L := by
  change t∈sliceRegion .low 1 at ht
  change shift k t∈sliceRegion .low 1
  rw [←exponential_preimage] at ht ⊢
  change Complex.exp (shift k t) ∈ omegaRegion
  rwa [exp_shift]

def periodHomeomorphism (k : ℤ) : L ≃ₜ L where
  toFun t := ⟨shift k t,shift_low k t.prop⟩
  invFun t := ⟨shift (-k) t,shift_low (-k) t.prop⟩
  left_inv t := Subtype.ext (by change shift (-k) (shift k (t:ℂ))=(t:ℂ);simp [shift])
  right_inv t := Subtype.ext (by change shift k (shift (-k) (t:ℂ))=(t:ℂ);simp [shift])
  continuous_toFun := (continuous_subtype_val.add continuous_const).subtype_mk _
  continuous_invFun := (continuous_subtype_val.add continuous_const).subtype_mk _

theorem cover_shift (k : ℤ) : lowCover ∘ periodHomeomorphism k=lowCover := by
  funext t
  apply Subtype.ext
  change Complex.sinh (shift k t)=Complex.sinh t
  rw [←omega_exp,exp_shift,omega_exp]

theorem exterior_cover_fibers {u v : L} (h : lowCover u=lowCover v) :
    ∃ k : ℤ,(u:ℂ)=shift k (v:ℂ) := by
  have h₁ := congrArg Subtype.val h
  change Complex.sinh (u:ℂ)=Complex.sinh (v:ℂ) at h₁
  have he : Complex.exp (u:ℂ)=Complex.exp (v:ℂ) := by
    have hu : Complex.exp (u:ℂ)∈omegaRegion := (Set.ext_iff.mp exponential_preimage u).mpr u.prop
    have hv : Complex.exp (v:ℂ)∈omegaRegion := (Set.ext_iff.mp exponential_preimage v).mpr v.prop
    have hi := outside_biholomorphism.2.2.2.2.2
    apply hi.injOn hu hv
    rwa [omega_exp,omega_exp]
  obtain ⟨k,hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp he
  exact ⟨k,by unfold shift;rw [hk];ring⟩

theorem physical_equal_universal_cover :
    IsCoveringMap lowCover ∧ Surjective lowCover ∧ IsSimplyConnected L ∧
    (∀ k : ℤ,∃ e : L ≃ₜ L,(∀ t,(e t:ℂ)=shift k (t:ℂ)) ∧ lowCover ∘ e=lowCover) ∧
    (∀ e : L ≃ₜ L,lowCover ∘ e=lowCover → ∃ k : ℤ,∀ t,(e t:ℂ)=shift k (t:ℂ)) := by
  obtain ⟨_,hsc⟩ := slice_topology one_pos .low
  refine ⟨low_covering,low_cover_surjective,hsc,fun k=>⟨periodHomeomorphism k,fun _=>rfl,cover_shift k⟩,?_⟩
  intro e he
  let : SimplyConnectedSpace L := hsc
  let t : L := Classical.arbitrary L
  have hv : lowCover (e t)=lowCover t := congrFun he t
  obtain ⟨k,hk⟩ := exterior_cover_fibers hv
  have hp : e t=periodHomeomorphism k t := Subtype.ext hk
  have htotal := low_covering.eq_of_comp_eq e.continuous (periodHomeomorphism k).continuous
    (he.trans (cover_shift k).symm) t hp
  exact ⟨k,fun u=>congrArg Subtype.val (congrFun htotal u)⟩

end LinIsing.UISDC.EqualRatio
