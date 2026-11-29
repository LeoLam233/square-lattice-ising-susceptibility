import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import IsingCommon.UISDCComponents
import IsingCommon.UISDCFrontier
import IsingCommon.UISDCRoot
import IsingCommon.UISDCExternalSite
import IsingCommon.UISDCImplicitSupport

/-! Sec. 3 actual local analytic continuation in the two couplings and a
complex angular variable. All real-parameter values are linked to the
unique disk root already used in the form-factor coefficient. -/
noncomputable section
namespace LinIsing.UISDC.JointRoot
open Filter Set
open scoped Topology

abbrev Point := Coupling × ℂ
def num (X : Point) : ℂ := A X.1 - T X.1*Complex.cos X.2
def F (X : Point) (u : ℂ) : ℂ := S X.1 * u^2-2*num X*u+S X.1

def root (X : Point) : ℂ := by
  classical
  exact if he : ∃ u, F X u=0 ∧ ‖u‖<1 then he.choose else 0

theorem unique {X : Point} (hreg : S X.1≠0 ∨ num X≠0) {u v : ℂ}
    (hu : F X u=0) (hv : F X v=0) (hu' : ‖u‖<1) (hv' : ‖v‖<1) : u=v := by
  by_cases hs : S X.1=0
  · have hn := hreg.resolve_left (not_not.mpr hs)
    simp [F,hs,hn] at hu hv
    exact hu.trans hv.symm
  have quad {t : ℂ} (h : F X t=0) : Angular.rootEquation (num X/S X.1) t := by
    unfold Angular.rootEquation
    field_simp
    unfold F at h
    linear_combination h
  exact Angular.root_unique (quad hu) (quad hv) hu' hv'

theorem root_of_witness {X : Point} (hreg : S X.1≠0 ∨ num X≠0) {u : ℂ}
    (h : F X u=0) (hh : ‖u‖<1) : root X=u := by
  let ex : ∃ v, F X v=0 ∧ ‖v‖<1 := ⟨u,h,hh⟩
  rw [root,dite_eq_left ex]
  exact unique hreg ex.choose_spec.1 h ex.choose_spec.2 hh

theorem on_real (K : Coupling) (hK : K∉spectrum) (q : ℝ) :
    root (K,(q:ℂ))=physicalRoot K q := by
  have hnum : num (K,(q:ℂ))=angularNumerator K q := by simp [num,angularNumerator,Complex.ofReal_cos]
  have hs := physicalRoot_spec hK q
  apply root_of_witness
  · by_cases hh : S K=0
    · right; rw [hnum]; exact numerator_ne_zero_on_axis hK hh q
    · exact Or.inl hh
  · unfold F; rw [hnum]; exact hs.1
  · exact hs.2

theorem F_analytic (X : Point) (u : ℂ) : AnalyticAt ℂ (fun p : Point × ℂ => F p.1 p.2) (X,u) := by
  have h₁ : AnalyticAt ℂ (fun p : Point × ℂ => p.1.1.1) (X,u) :=
    analyticAt_fst.comp_of_eq (analyticAt_fst.comp_of_eq analyticAt_fst rfl) rfl
  have h₂ : AnalyticAt ℂ (fun p : Point × ℂ => p.1.1.2) (X,u) :=
    analyticAt_snd.comp_of_eq (analyticAt_fst.comp_of_eq analyticAt_fst rfl) rfl
  have hq : AnalyticAt ℂ (fun p : Point × ℂ => p.1.2) (X,u) :=
    analyticAt_snd.comp_of_eq analyticAt_fst rfl
  have ht : AnalyticAt ℂ (fun p : Point × ℂ => p.2) (X,u) := analyticAt_snd
  have hz := (analyticAt_const (v:=(2:ℂ))).mul h₁
  have hw := (analyticAt_const (v:=(2:ℂ))).mul h₂
  have hs := Complex.analyticAt_sinh.comp_of_eq hz rfl
  have ha := (Complex.analyticAt_cosh.comp_of_eq hz rfl).mul (Complex.analyticAt_cosh.comp_of_eq hw rfl)
  have hn := ha.sub ((Complex.analyticAt_sinh.comp_of_eq hw rfl).mul (Complex.analyticAt_cos.comp_of_eq hq rfl))
  exact ((hs.mul (ht.pow 2)).sub (((analyticAt_const (v:=(2:ℂ))).mul hn).mul ht)).add hs

theorem scalar_derivative (X : Point) (u : ℂ) :
    deriv (F X) u = 2*S X.1*u-2*num X := by
  unfold F
  have h := (((hasDerivAt_pow 2 u).const_mul (S X.1)).sub ((hasDerivAt_id u).const_mul (2*num X))).add_const (S X.1)
  exact h.deriv.trans (by norm_num; ring)

theorem root_analytic {X : Point} {u : ℂ} (he : F X u=0) (hn : ‖u‖<1)
    (simple : 2*S X.1*u-2*num X≠0) : AnalyticAt ℂ root X := by
  obtain ⟨g,hg,heq,hF⟩ := ImplicitSupport.exists_analytic_scalar_root (F_analytic X u) he (by
    simpa only [scalar_derivative] using simple)
  apply hg.congr
  filter_upwards [hF,hg.continuousAt.norm.eventually_lt continuousAt_const (heq ▸ hn),
    (show Continuous (fun Y : Point => 2*S Y.1*u-2*num Y) by unfold num A S T z w; fun_prop).continuousAt.eventually_ne simple]
    with Y hY hsmall hD
  symm
  apply root_of_witness _ hY hsmall
  by_cases hs : S Y.1=0
  · right; intro ho; simp [hs,ho] at hD
  · exact Or.inl hs

theorem joint_at_real (K : Coupling) (hK : K∉spectrum) (q : ℝ) :
    AnalyticAt ℂ root (K,(q:ℂ)) := by
  have hs := physicalRoot_spec hK q
  have hnum : num (K,(q:ℂ))=angularNumerator K q := by simp [num,angularNumerator,Complex.ofReal_cos]
  apply root_analytic (u:=physicalRoot K q)
  · unfold F; rw [hnum]; exact hs.1
  · exact hs.2
  · simpa only [hnum] using physicalRoot_simple hK q

theorem coupling_analytic (K : Coupling) (hK : K∉spectrum) (q : ℝ) :
    AnalyticAt ℂ (fun L => physicalRoot L q) K := by
  have ha := (joint_at_real K hK q).comp_of_eq (analyticAt_id.prod (analyticAt_const (v:=(q:ℂ)))) rfl
  apply ha.congr
  filter_upwards [Frontier.spectrum_isClosed.isOpen_compl.mem_nhds hK] with L hL
  exact on_real L hL q

theorem complex_equation_near_real (K : Coupling) (hK : K∉spectrum) (q : ℝ) :
    ∀ᶠ Y in 𝓝 (K,(q:ℂ)), F Y (root Y)=0 := by
  let X : Point := (K,(q:ℂ))
  let u := physicalRoot K q
  have hn : num X=angularNumerator K q := by simp [X,num,angularNumerator,Complex.ofReal_cos]
  have hu := physicalRoot_spec hK q
  have he : F X u=0 := by unfold F; rw [hn]; exact hu.1
  have hd : deriv (F X) u≠0 := by rw [scalar_derivative,hn]; exact physicalRoot_simple hK q
  obtain ⟨g,hg,heq,hF⟩ := ImplicitSupport.exists_analytic_scalar_root (F_analytic X u) he hd
  filter_upwards [hF,hg.continuousAt.norm.eventually_lt continuousAt_const (show ‖g X‖<1 by rw [heq]; exact hu.2)] with Y hY hsmall
  have hex : ∃ v, F Y v=0 ∧ ‖v‖<1 := ⟨g Y,hY,hsmall⟩
  rw [root,dite_eq_left hex]
  exact hex.choose_spec.1

theorem positive_physical_value (phase : Phase) {x y : ℝ} (h : realPhase phase x y) (q : ℝ) :
    root (((x:ℂ),(y:ℂ)),(q:ℂ))=(Real.exp (-External.gamma x y q):ℂ) ∧
      0<Real.exp (-External.gamma x y q) ∧ Real.exp (-External.gamma x y q)<1 := by
  have hs : S ((x:ℂ),(y:ℂ))≠0 := by
    unfold S z
    have hh := (Real.sinh_pos_iff.mpr (show (0:ℝ)<2*x by linarith [h.1])).ne'
    simpa only [Complex.ofReal_ne_zero, Complex.ofReal_sinh, Complex.ofReal_mul, Complex.ofReal_ofNat]
      using (show ((Real.sinh (2*x):ℝ):ℂ)≠0 from by exact_mod_cast hh)
  exact ⟨(on_real _ (Components.real_point_out phase h) q).trans (by
    rw [physicalRoot,ite_eq_right hs]; exact External.published_root_is_angular phase h q),
    Real.exp_pos _,Real.exp_lt_one_iff.mpr (neg_neg_of_pos (External.gamma_pos phase h q))⟩

private theorem real_root_cont (L : Set Coupling) (hL : L⊆spectrumᶜ) :
    ContinuousOn (fun p : Coupling × ℝ => physicalRoot p.1 p.2) (L ×ˢ Icc 0 Real.pi) := by
  intro X h
  have hb : ContinuousAt (fun p : Coupling × ℝ => (p.1,(p.2:ℂ))) X :=
    (continuous_fst.prodMk (Complex.continuous_ofReal.comp continuous_snd)).continuousAt
  have ha : ContinuousAt (fun p : Coupling × ℝ => root (p.1,(p.2:ℂ))) X :=
    (joint_at_real X.1 (hL h.1) X.2).continuousAt.comp (f := fun p : Coupling × ℝ => (p.1,(p.2:ℂ))) hb
  apply ha.continuousWithinAt.congr
  · intro p hp
    exact (on_real p.1 (hL hp.1) p.2).symm
  · exact (on_real X.1 (hL h.1) X.2).symm

set_option maxHeartbeats 1200000 in
theorem compact_modulus_gap {L : Set Coupling} (hc : IsCompact L) (hL : L⊆spectrumᶜ) :
    ∃ c : ℝ, c<1 ∧ ∀ K∈L, ∀ q : ℝ, ‖physicalRoot K q‖≤c := by
  rcases L.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0,zero_lt_one,by simp⟩
  obtain ⟨X,hX,hmax⟩ := (hc.prod (isCompact_Icc (α:=ℝ))).exists_isMaxOn
    (hne.prod (nonempty_Icc.mpr Real.pi_pos.le)) (real_root_cont L hL).norm
  refine ⟨‖physicalRoot X.1 X.2‖,(physicalRoot_spec (hL hX.1) X.2).2,?_⟩
  intro K hK q
  have he : physicalRoot K (Real.arccos (Real.cos q)) = physicalRoot K q := by
    unfold physicalRoot angularEnergy angularNumerator
    rw [Real.cos_arccos (Real.neg_one_le_cos q) (Real.cos_le_one q)]
  rw [←he]
  exact hmax (show (K,Real.arccos (Real.cos q))∈L ×ˢ Icc 0 Real.pi from
    ⟨hK,Real.arccos_nonneg _,Real.arccos_le_pi _⟩)

end LinIsing.UISDC.JointRoot
