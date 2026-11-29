import IsingCommon.UISDCBranches
import Mathlib.Topology.MetricSpace.Thickening

/-! The original physical dispersion denominator on the actual bidisk
annuli.  The gap is uniform in both contour variables and the coupling. -/
noncomputable section
namespace LinIsing.UISDC.SiteAnnulus
open Set Metric Filter
open scoped Topology

theorem unit_value (v : ℂ) (hv : ‖v‖=1) : (v+v⁻¹)/2=(v.re:ℂ) := by
  rw [Complex.inv_eq_conj hv,Complex.add_conj]
  push_cast
  ring

theorem unit_nonvanishing {K : Coupling} (hK : K∉spectrum) {v w' : ℂ}
    (hv : ‖v‖=1) (hw : ‖w'‖=1) : dispersion K v w'≠0 := by
  intro he
  apply hK
  have h₁ := Complex.abs_re_le_norm v
  have h₂ := Complex.abs_re_le_norm w'
  rw [hv] at h₁
  rw [hw] at h₂
  refine ⟨v.re,abs_le.mp h₁,w'.re,abs_le.mp h₂,?_⟩
  rw [←unit_value v hv,←unit_value w' hw]
  unfold dispersion at he
  linear_combination he

theorem continuous_at {K : Coupling} {v w' : ℂ} (hv : v≠0) (hw : w'≠0) :
    ContinuousAt (fun X : Coupling × (ℂ × ℂ) => dispersion X.1 X.2.1 X.2.2) (K,(v,w')) := by
  unfold dispersion A S T z w
  fun_prop (disch := assumption)

private theorem normalized {v : ℂ} (h₀ : 0<‖v‖) (h₁ : ‖v‖≤1) :
    ∃ u : ℂ, ‖u‖=1 ∧ dist v u=1-‖v‖ := by
  let u := ‖v‖⁻¹ • v
  have hnorm : ‖u‖=1 := by
    simp only [u,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr h₀),inv_mul_cancel₀ h₀.ne']
  have hv : ‖v‖ • u=v := by simp [u,h₀.ne']
  refine ⟨u,hnorm,?_⟩
  calc
    dist v u = ‖(‖v‖-1) • u‖ := by rw [dist_eq_norm,sub_smul,one_smul,hv]
    _ = 1-‖v‖ := by rw [norm_smul,hnorm,mul_one,Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr h₁)]; ring

/-- A common positive lower bound for |D| on the actual two annuli; all
couplings lie in the same open neighborhood and all radii share the chosen r. -/
theorem common_annular_gap {L : Set Coupling} (hL : IsCompact L) (hs : L⊆spectrumᶜ) :
    ∃ V : Set Coupling, IsOpen V ∧ L⊆V ∧ ∃ r : ℝ, 0<r ∧ r<1 ∧ ∃ c>0,
      ∀ K∈V, ∀ v w' : ℂ, r≤‖v‖ → ‖v‖≤1 → r≤‖w'‖ → ‖w'‖≤1 → c≤‖dispersion K v w'‖ := by
  rcases L.eq_empty_or_nonempty with rfl | hne
  · exact ⟨∅,isOpen_empty,Subset.rfl,1/2,by norm_num,by norm_num,1,zero_lt_one,by simp⟩
  let T₂ := sphere (0:ℂ) 1 ×ˢ sphere (0:ℂ) 1
  have hT : IsCompact T₂ := (isCompact_sphere _ _).prod (isCompact_sphere _ _)
  have h1 : (1:ℂ)∈sphere 0 1 := by simp
  have hnT : T₂.Nonempty := ⟨(1,1),h1,h1⟩
  let f := fun X : Coupling × (ℂ × ℂ) => dispersion X.1 X.2.1 X.2.2
  have unit {Y : ℂ × ℂ} (h : Y∈T₂) : ‖Y.1‖=1 ∧ ‖Y.2‖=1 := by
    simpa only [T₂,mem_prod,mem_sphere,dist_zero_right] using h
  have hcont : ContinuousOn f (L ×ˢ T₂) := by
    intro X hX
    obtain ⟨hv,hw⟩ := unit hX.2
    exact (continuous_at (by intro h; simp [h] at hv) (by intro h; simp [h] at hw)).continuousWithinAt
  obtain ⟨X,hX,hmin⟩ := (hL.prod hT).exists_isMinOn (hne.prod hnT) hcont.norm
  let c := ‖f X‖/2
  have hpos : 0<‖f X‖ := norm_pos_iff.mpr (unit_nonvanishing (hs hX.1) (unit hX.2).1 (unit hX.2).2)
  have hc : 0<c := half_pos hpos
  let good := {Y : Coupling × (ℂ × ℂ) | Y.2.1≠0 ∧ Y.2.2≠0 ∧ c<‖f Y‖}
  have hgood : IsOpen good := by
    rw [isOpen_iff_mem_nhds]
    intro Y ⟨hv,hw,hn⟩
    exact ((continuous_fst.comp continuous_snd).continuousAt.eventually_ne hv).and
      (((continuous_snd.comp continuous_snd).continuousAt.eventually_ne hw).and
        (continuousAt_const.eventually_lt (continuous_at hv hw).norm hn))
  have hsub : L ×ˢ T₂ ⊆ good := by
    intro Y hY
    obtain ⟨hv,hw⟩ := unit hY.2
    exact ⟨by intro h; simp [h] at hv, by intro h; simp [h] at hw,
      (half_lt_self hpos).trans_le (hmin hY)⟩
  obtain ⟨V,W,hV,hW,hLV,hTW,hVW⟩ := generalized_tube_lemma hL hT hgood hsub
  obtain ⟨δ,hδ,hstrip⟩ := hT.exists_thickening_subset_open hW hTW
  let r := max (1/2:ℝ) (1-δ/2)
  have hr₀ : 0<r := lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) (le_max_left _ _)
  have hr₁ : r<1 := max_lt (by norm_num) (by linarith)
  refine ⟨V,hV,hLV,r,hr₀,hr₁,c,hc,?_⟩
  intro K hK v w' hv hv₁ hw hw₁
  obtain ⟨u,hu,hvu⟩ := normalized (hr₀.trans_le hv) hv₁
  obtain ⟨t,ht,hwt⟩ := normalized (hr₀.trans_le hw) hw₁
  have hVW' : (v,w')∈W := by
    apply hstrip
    apply mem_thickening_iff.mpr
    refine ⟨(u,t),⟨by simpa [mem_sphere] using hu,by simpa [mem_sphere] using ht⟩,?_⟩
    rw [Prod.dist_eq,hvu,hwt]
    have hr : 1-δ/2≤r := le_max_right _ _
    exact max_lt (by linarith) (by linarith)
  exact (hVW (show (K,(v,w'))∈V ×ˢ W from ⟨hK,hVW'⟩)).2.2.le

theorem chosen_radius_safe {K : Coupling} (hK : K∉spectrum) : safeRadius K (circleRadius K) := by
  obtain ⟨V,_,hm,r,hr,hr1,c,hc,hd⟩ := common_annular_gap (isCompact_singleton (x:=K))
    (show ({K}:Set Coupling)⊆spectrumᶜ from singleton_subset_iff.mpr hK)
  have hs : safeRadius K r := by
    refine ⟨hr,hr1,?_⟩
    intro v w' h₁ h₂ h₃ h₄
    exact norm_pos_iff.mp (hc.trans_le (hd K (hm (mem_singleton K)) v w' h₁ h₂ h₃ h₄))
  have he : ∃ r, safeRadius K r := ⟨r,hs⟩
  rw [circleRadius,dite_eq_left he]
  exact he.choose_spec

end LinIsing.UISDC.SiteAnnulus
