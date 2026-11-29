import IsingCommon.UISDCPhysicalChart

/-! In the physical edge chart the original spectral square is the closed
side of the flat face. The two inverse real coefficients are computed here. -/
noncomputable section
namespace LinIsing.UISDC.RegularFace
open Set Metric Filter Real Complex
open scoped Topology

def displacement (X : Coupling) : ℝ := X.1.im/X.2.im
def freeCoordinate (X : Coupling) : ℝ := X.1.re-X.2.re*displacement X

theorem reconstruction (X : Coupling) (hB : X.2.im≠0) :
    X.1=(freeCoordinate X:ℂ)+X.2*(displacement X:ℂ) := by
  apply Complex.ext
  · simp [freeCoordinate]
  · simp [displacement]
    field_simp

theorem chart_represents {K : Coupling} (e a b : ℝ) (hS : S K≠0) :
    represents K a b ↔ (edgeChart e K).1=(a:ℂ)+(Frontier.ratioB K)*(b-e:ℝ) := by
  change A K=S K*(a:ℂ)+T K*(b:ℂ) ↔ A K/S K-(e:ℂ)*(T K/S K)=(a:ℂ)+(T K/S K)*((b-e:ℝ):ℂ)
  push_cast
  field_simp
  constructor <;> intro h <;> linear_combination h

theorem chart_endpoint {K : Coupling} {a e : ℝ} (hS : S K≠0) (hr : represents K a e) :
    edgeChart e K=((a:ℂ),Frontier.ratioB K) := by
  refine Prod.ext ?_ rfl
  simpa only [sub_self,Complex.ofReal_zero,mul_zero,add_zero] using (chart_represents e a e hS).mp hr

theorem chart_coefficients {K : Coupling} (e : ℝ) (hS : S K≠0) (hB : (Frontier.ratioB K).im≠0) :
    K∈spectrum ↔ freeCoordinate (edgeChart e K)∈Icc (-1:ℝ) 1 ∧
      e+displacement (edgeChart e K)∈Icc (-1:ℝ) 1 := by
  let X := edgeChart e K
  have hr : represents K (freeCoordinate X) (e+displacement X) := by
    apply (chart_represents e _ _ hS).mpr
    rw [add_sub_cancel_left]
    exact reconstruction (edgeChart e K) hB
  constructor
  · rintro ⟨a,ha,b,hb,he⟩
    obtain ⟨rfl,rfl⟩ := representation_unique hS hB he hr
    exact ⟨ha,hb⟩
  · rintro ⟨ha,hb⟩
    exact ⟨_,ha,_,hb,hr⟩

theorem endpoint_halfspace {e d : ℝ} (he : |e|=1) (hd : |d|<1) :
    e+d∈Icc (-1:ℝ) 1 ↔ e*d≤0 := by
  have hh := abs_lt.mp hd
  rcases abs_choice e with h|h
  · have : e=1 := h.symm.trans he
    subst e
    change (-1≤1+d ∧ 1+d≤1) ↔ 1*d≤0
    constructor <;> intro ha
    · linarith [ha.2]
    · constructor <;> linarith [hh.1]
  · have : e= -1 := by linarith
    subst e
    change (-1≤-1+d ∧ -1+d≤1) ↔ -1*d≤0
    constructor <;> intro ha
    · linarith [ha.1]
    · constructor <;> linarith [hh.2]

theorem halfspace_clear_denominator (e x y B : ℝ) (hy : 0<y*B) :
    e*(x/y)≤0 ↔ e*B*x≤0 := by
  have hn : y≠0 := fun h=>(by simp [h] at hy)
  have he : e*(x/y)*(y*B)=e*B*x := by field_simp
  rw [←he]
  constructor
  · intro hi
    exact mul_nonpos_of_nonpos_of_nonneg hi hy.le
  · exact fun hi => nonpos_of_mul_nonpos_left hi hy

theorem chart_control {a : ℝ} {B : ℂ} (ha : |a|<1) (hB : B.im≠0) :
    ∀ᶠ X : Coupling in 𝓝 ((a:ℂ),B),freeCoordinate X∈Ioo (-1:ℝ) 1 ∧
      |displacement X|<1 ∧ 0<X.2.im*B.im := by
  let x : Coupling := ((a:ℂ),B)
  have dh : ContinuousAt displacement x := by unfold displacement;fun_prop (disch:=exact hB)
  have ah : ContinuousAt freeCoordinate x := by unfold freeCoordinate;fun_prop (disch:=exact dh)
  have b₀ : ContinuousAt (fun X : Coupling=>X.2.im*B.im) x := by fun_prop
  have az : freeCoordinate x=a := by simp [freeCoordinate,displacement,x]
  have dz : displacement x=0 := by simp [displacement,x]
  have hz : ∀ᶠ X in 𝓝 x,freeCoordinate X∈Ioo (-1:ℝ) 1 := ah (isOpen_Ioo.mem_nhds (show freeCoordinate x∈Ioo (-1:ℝ) 1 by rw [az];exact abs_lt.mp ha))
  have hs := dh.abs.tendsto.eventually_lt_const (show |displacement x|<1 by rw [dz];norm_num)
  have hb := b₀.tendsto.eventually_const_lt (show 0<x.2.im*B.im from mul_self_pos.mpr hB)
  exact hz.and (hs.and hb)

theorem locally_flat_spectrum {K : Coupling} {e B : ℝ} (hS : S K≠0) (he : |e|=1)
    (h : freeCoordinate (edgeChart e K)∈Ioo (-1:ℝ) 1 ∧ |displacement (edgeChart e K)|<1 ∧
      0<(edgeChart e K).2.im*B) :
    K∈spectrum ↔ e*B*(edgeChart e K).1.im≤0 := by
  have hn : (Frontier.ratioB K).im≠0 := fun hz => by
    have := h.2.2
    change 0<(Frontier.ratioB K).im*B at this
    simp [hz] at this
  rw [chart_coefficients e hS hn,and_iff_right (Ioo_subset_Icc_self h.1),endpoint_halfspace he h.2.1]
  exact halfspace_clear_denominator _ _ _ _ h.2.2
end LinIsing.UISDC.RegularFace
