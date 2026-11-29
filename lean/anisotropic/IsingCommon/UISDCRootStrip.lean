import IsingCommon.UISDCJointRoot
import Mathlib.Topology.MetricSpace.Thickening

/-! A compact family has a common strip for the same selected physical root,
including a neighborhood in both coupling variables. -/
noncomputable section
namespace LinIsing.UISDC.JointRoot
open Set Filter Metric
open scoped Topology

theorem periodic_equation (K : Coupling) (q u : ℂ) (k : ℤ) :
    F (K,q-k*(2*(Real.pi:ℂ))) u=F (K,q) u := by
  simp only [F,num,Complex.cos_sub_int_mul_two_pi]

theorem periodic_root (K : Coupling) (q : ℂ) (k : ℤ) :
    root (K,q-k*(2*(Real.pi:ℂ)))=root (K,q) := by
  let select (g : ℂ → ℂ) : ℂ := by
    classical
    exact if he : ∃ u, g u=0 ∧ ‖u‖<1 then he.choose else 0
  exact congrArg select (funext (fun u => periodic_equation K q u k))

/-- In the full angular covering plane the same witnessing strip and coupling
neighborhood work simultaneously for every representative of every angle. -/
theorem compact_complex_strip {L : Set Coupling} (hc : IsCompact L) (hL : L⊆spectrumᶜ) :
    ∃ V : Set Coupling, IsOpen V ∧ L⊆V ∧ ∃ δ>0, ∃ r : ℝ, r<1 ∧
      ∀ K∈V, ∀ q : ℂ, |q.im|<δ →
        AnalyticAt ℂ root (K,q) ∧ F (K,q) (root (K,q))=0 ∧ ‖root (K,q)‖<r := by
  obtain ⟨c,hc1,hcL⟩:=compact_modulus_gap hc hL
  let r := (c+1)/2
  have hcr : c<r := by dsimp [r]; linarith
  have hr : r<1 := by dsimp [r]; linarith
  let good : Set Point := {X | AnalyticAt ℂ root X ∧ ‖root X‖<r ∧ ∀ᶠ Y in 𝓝 X, F Y (root Y)=0}
  have hgood : IsOpen good := by
    rw [isOpen_iff_mem_nhds]
    intro X hX
    obtain ⟨ha,hn,he⟩ := hX
    exact ha.eventually_analyticAt.and ((ha.continuousAt.norm.eventually_lt continuousAt_const hn).and
      he.eventually_nhds)
  let J := Complex.ofReal '' Icc (0:ℝ) (2*Real.pi)
  have hJ : IsCompact J := isCompact_Icc.image Complex.continuous_ofReal
  have hp : L ×ˢ J ⊆ good := by
    rintro ⟨K,q⟩ ⟨hK,⟨s,_,rfl⟩⟩
    refine ⟨joint_at_real K (hL hK) s,?_,complex_equation_near_real K (hL hK) s⟩
    rw [on_real K (hL hK) s]
    exact (hcL K hK s).trans_lt hcr
  obtain ⟨V,U,hV,hU,hLV,hJU,hVU⟩ := generalized_tube_lemma hc hJ hgood hp
  obtain ⟨δ,hδ,hthick⟩ := hJ.exists_thickening_subset_open hU hJU
  refine ⟨V,hV,hLV,δ,hδ,r,hr,?_⟩
  intro K hK q hq
  have ht : (0:ℝ)<2*Real.pi := by positivity
  let k := toIcoDiv ht 0 q.re
  let v := q-(k:ℂ)*(2*(Real.pi:ℂ))
  have hvre : v.re=toIcoMod ht 0 q.re := by
    simp [v,k,Complex.sub_re,Complex.mul_re,self_sub_toIcoDiv_mul]
  have hvim : v.im=q.im := by simp [v,Complex.mul_im]
  have hJr : (v.re:ℂ)∈J := by
    refine ⟨v.re,?_,rfl⟩
    rw [hvre]
    exact Ico_subset_Icc_self (toIcoMod_mem_Ico' ht q.re)
  have hUv : v∈U := by
    apply hthick
    apply mem_thickening_iff.mpr
    refine ⟨(v.re:ℂ),hJr,?_⟩
    rw [Complex.dist_of_re_eq (by simp),Complex.ofReal_im,Real.dist_eq,sub_zero,hvim]
    exact hq
  obtain ⟨ha,hn,he⟩ := hVU (show (K,v)∈V ×ˢ U from ⟨hK,hUv⟩)
  have hvv : root (K,v)=root (K,q) := periodic_root K q k
  have hat := ha.fun_comp_of_eq (x := (K,q)) (f:=fun X : Point => (X.1,X.2-(k:ℂ)*(2*(Real.pi:ℂ))))
    (analyticAt_fst.prod (analyticAt_snd.sub (analyticAt_const (v:=(k:ℂ)*(2*(Real.pi:ℂ)))))) rfl
  refine ⟨hat.congr (Filter.Eventually.of_forall fun X => periodic_root X.1 X.2 k),?_,hvv ▸ hn⟩
  have hh : F (K,v) (root (K,v))=0 := mem_of_mem_nhds (s := {Y : Point | F Y (root Y)=0}) he
  rw [hvv,periodic_equation] at hh
  exact hh

end LinIsing.UISDC.JointRoot
