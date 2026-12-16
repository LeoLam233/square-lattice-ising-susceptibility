import IsingCommon.UISDCLocalGaussianCurve

/-! Uniform physical branch and pair gaps for the true negative endpoint,
simultaneously on all angles and the full compact range of B. -/
namespace LinIsing.UISDC.Negative
noncomputable section
open Set Filter Complex Metric
open scoped Topology

theorem central_angular_branch {φ : ℝ} (h₀ : 0<φ) (hπ : φ<Real.pi) {B : ℂ} (hB : B.im<0) (q : ℝ) :
    AnalyticAt ℂ arcoshLift (edgeSpectral φ (fun _ => B) 0 q) ∧
      (negativeAngularRoot φ 0 B q).im<0 ∧ ‖negativeAngularRoot φ 0 B q‖≤1 := by
  let W := edgeSpectral φ (fun _ => B) 0 (q:ℂ)
  have he : W=(Real.cos φ:ℂ)+B*((Real.cos q-1:ℝ):ℂ) := by
    dsimp only [W,edgeSpectral];push_cast;ring
  by_cases h : Real.cos q=1
  · have hW : W=(Real.cos φ:ℂ) := by rw [he,h,sub_self,ofReal_zero,mul_zero,add_zero]
    change AnalyticAt ℂ arcoshLift W ∧ (ISO.upperRoot W).im<0 ∧ ‖ISO.upperRoot W‖≤1
    rw [hW,ISO.upperRoot_im_at_angle h₀ hπ,ISO.upperRoot_at_angle_exp h₀ hπ]
    exact ⟨arcoshLift_analytic_at_angle h₀ hπ,neg_lt_zero.mpr (Real.sin_pos_of_pos_of_lt_pi h₀ hπ),by rw [norm_exp,Complex.neg_re,Complex.mul_re,ofReal_re,I_re,ofReal_im,I_im];norm_num⟩
  · have hw : 0<W.im := by
      rw [he,Complex.add_im,ofReal_im,zero_add,Complex.mul_im,ofReal_im,ofReal_re,mul_zero,zero_add]
      exact mul_pos_of_neg_of_neg hB (sub_neg.mpr (lt_of_le_of_ne (Real.cos_le_one _) h))
    have hu := physical_upper_root hw
    exact ⟨hu.2.2.2,hu.1,hu.2.1.le⟩

theorem reciprocal_lower_gap {d : ℝ} (hd : 0<d) {u v : ℂ} (hu : u.im ≤ -d) (hv : v.im ≤ -d) :
    d^2≤‖1-u*v‖ := by
  have hui : u.im<0 := hu.trans_lt (neg_lt_zero.mpr hd)
  have hne : u≠0 := by intro h;rw [h,zero_im] at hui;exact lt_irrefl _ hui
  have hi : 0≤(u⁻¹).im := by rw [Complex.inv_im];exact div_nonneg (neg_nonneg.mpr hui.le) (Complex.normSq_nonneg u)
  have hnorm : d≤‖u‖ := (by rw [abs_of_neg hui];linarith only [hu] : d≤|u.im|).trans (Complex.abs_im_le_norm u)
  have hsub : d≤‖u⁻¹-v‖ := by
    have hh : d≤(u⁻¹-v).im := by rw [sub_im];linarith only [hi,hv]
    exact (hh.trans (le_abs_self _)).trans (Complex.abs_im_le_norm _)
  calc _=d*d := sq _
       _≤‖u‖*‖u⁻¹-v‖ := mul_le_mul hnorm hsub hd.le (norm_nonneg _)
       _=‖1-u*v‖ := by rw [←norm_mul,mul_sub,mul_inv_cancel₀ hne]

abbrev TorusParameter := ℂ × (ℂ × ℝ)

def coefficientAngleSet (b M : ℝ) : Set (ℂ×ℝ) :=
  (closedBall (0:ℂ) M ∩ {z : ℂ | z.im≤ -b}) ×ˢ Icc (-Real.pi) Real.pi

theorem compact_coefficient_angles (b M : ℝ) : IsCompact (coefficientAngleSet b M) :=
  ((isCompact_closedBall (0:ℂ) M).inter_right (isClosed_le continuous_im continuous_const)).prod isCompact_Icc

theorem compact_angular_branch {φ b : ℝ} (h₀ : 0<φ) (hπ : φ<Real.pi) (hb : 0<b) (M : ℝ) :
    ∃ r>0,∃ d>0,∃ C>0,∀ (t B : ℂ) (q : ℝ),t∈closedBall 0 r → (B,q)∈coefficientAngleSet b M →
      AnalyticAt ℂ arcoshLift (edgeSpectral φ (fun _ => B) t q) ∧
      (negativeAngularRoot φ t B q).im ≤ -d ∧ ‖negativeAngularRoot φ t B q‖≤C := by
  let W (p : TorusParameter) := edgeSpectral φ (fun _ => p.2.1) p.1 (p.2.2:ℂ)
  let u (p : TorusParameter) := negativeAngularRoot φ p.1 p.2.1 (p.2.2:ℂ)
  let V : Set TorusParameter := {p | AnalyticAt ℂ arcoshLift (W p) ∧ (u p).im<0}
  let K := coefficientAngleSet b M
  have hW : Continuous W := by unfold W edgeSpectral;fun_prop
  have hur {p : TorusParameter} (h : AnalyticAt ℂ arcoshLift (W p)) : ContinuousAt u p := by
    change ContinuousAt (fun p => ISO.upperRoot (W p)) p
    simp_rw [←exp_neg_arcoshLift]
    exact Complex.continuous_exp.continuousAt.comp ((h.continuousAt.comp hW.continuousAt).neg)
  have hV : IsOpen V := by
    apply isOpen_iff_mem_nhds.mpr
    intro p hp
    have hh : (u p).im<0 := hp.2
    exact (hW.continuousAt.tendsto.eventually hp.1.eventually_analyticAt).and
      ((Complex.continuous_im.continuousAt.comp (hur hp.1)).eventually_lt continuousAt_const hh)
  have hk := compact_coefficient_angles b M
  have hinc : ({0}:Set ℂ) ×ˢ K ⊆ V := by
    rintro ⟨t,B,q⟩ ⟨ht,hq⟩
    obtain rfl : t=0 := ht
    have hB : B.im<0 := hq.1.2.trans_lt (neg_lt_zero.mpr hb)
    have h := central_angular_branch h₀ hπ hB q
    exact ⟨h.1,h.2.1⟩
  obtain ⟨U,Z,hU,_,hzero,hZ,hs⟩ := generalized_tube_lemma isCompact_singleton hk hV hinc
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds (hzero (mem_singleton _)))
  let T := closedBall (0:ℂ) (r/2) ×ˢ K
  have hT : IsCompact T := (isCompact_closedBall _ _).prod hk
  have hTV (p : TorusParameter) (hp : p∈T) : p∈V := hs ⟨hball (closedBall_subset_ball (half_lt_self hr) hp.1),hZ hp.2⟩
  have huc : ContinuousOn u T := fun p hp => (hur (hTV p hp).1).continuousWithinAt
  have hf : ContinuousOn (fun p => (-(u p).im)⁻¹) T :=
    (Complex.continuous_im.comp_continuousOn huc).neg.inv₀ (fun p hp => (neg_pos.mpr (hTV p hp).2).ne')
  obtain ⟨A,hA⟩ := hT.bddAbove_image huc.norm
  obtain ⟨D,hD⟩ := hT.bddAbove_image hf
  let D' := max 1 D
  have hD' : 0<D' := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨r/2,half_pos hr,1/D',one_div_pos.mpr hD',max 1 A,zero_lt_one.trans_le (le_max_left _ _),?_⟩
  intro t B q ht hq
  let p : TorusParameter := (t,B,q)
  have hp : p∈T := ⟨ht,hq⟩
  have h := hTV p hp
  have hi : 0< -(u p).im := neg_pos.mpr h.2
  have hinv : 1/(-(u p).im)≤D' := by
    rw [one_div]
    exact (hD ⟨p,hp,rfl⟩).trans (le_max_right _ _)
  have hl := (div_le_iff₀ hi).mp hinv
  have hh : 1/D'≤ -(u p).im := (div_le_iff₀ hD').mpr (by linarith only [hl,mul_comm D' (-(u p).im)])
  exact ⟨h.1,by change (u p).im ≤ -(1/D');linarith only [hh],(hA ⟨p,hp,rfl⟩).trans (le_max_right _ _)⟩

end
end LinIsing.UISDC.Negative
