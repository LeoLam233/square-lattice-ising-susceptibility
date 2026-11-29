import IsingCommon.UISDCLocalGaussianBranch
import IsingCommon.UISDCLocalInwardDamping
import IsingCommon.UISDCLocalTransferAnalytic

/-! All independent angular dispersions have the same analytic disk and
temperature derivative bound on each compact range of physical parameters. -/
namespace LinIsing.UISDC.Negative
noncomputable section
open Set Filter Complex Metric
open scoped Topology BigOperators

theorem dispersion_norm_from_root {d A : ℝ} (hd : 0<d) {W : ℂ} (hi : (ISO.upperRoot W).im ≤ -d)
    (hu : ‖ISO.upperRoot W‖≤A) : ‖arcoshLift W‖≤|Real.log d|+|Real.log A|+Real.pi := by
  let u := ISO.upperRoot W
  have hlow : d≤‖u‖ := (show d≤|u.im| by rw [abs_of_neg (hi.trans_lt (neg_lt_zero.mpr hd))];linarith only [hi]).trans (Complex.abs_im_le_norm u)
  have hl := Real.log_le_log hd hlow
  have hh := Real.log_le_log (hd.trans_le hlow) hu
  have hab : |Real.log ‖u‖|≤|Real.log d|+|Real.log A| := abs_le.mpr ⟨by linarith only [hl,neg_abs_le (Real.log d),abs_nonneg (Real.log A)],by linarith only [hh,le_abs_self (Real.log A),abs_nonneg (Real.log d)]⟩
  change ‖-log u‖≤_
  rw [norm_neg]
  exact (Complex.norm_le_abs_re_add_abs_im (log u)).trans (add_le_add (by simpa only [Complex.log_re] using hab) (by simpa only [Complex.log_im] using abs_arg_le_pi u))

theorem dispersion_on_temp_disk {φ q : ℝ} {B : ℂ→ℂ} {z : ℂ} {d A : ℝ} (hd : 0<d)
    (hB : AnalyticAt ℂ B z) (h : AnalyticAt ℂ arcoshLift (edgeSpectral φ B z (q:ℂ)))
    (hi : (negativeAngularRoot φ z (B z) q).im ≤ -d) (hn : ‖negativeAngularRoot φ z (B z) q‖≤A) :
    AnalyticAt ℂ (fun t : ℂ => edgeDispersion φ B t (q:ℂ)) z ∧
    ‖edgeDispersion φ B z (q:ℂ)‖≤|Real.log d|+|Real.log A|+Real.pi := by
  have ha : AnalyticAt ℂ (fun t : ℂ => edgeSpectral φ B t (q:ℂ)) z :=
    analyticAt_const.add (hB.mul ((analyticAt_id.sub analyticAt_const).add analyticAt_const))
  exact ⟨h.comp_of_eq ha rfl,dispersion_norm_from_root (W:=edgeSpectral φ B z (q:ℂ)) hd hi hn⟩

theorem half_disk_temperature_derivative {g : ℂ→ℂ} {R H : ℝ} (hR : 0<R)
    (hall : ∀ z∈closedBall (0:ℂ) R,AnalyticAt ℂ g z ∧ ‖g z‖≤H) :
    AnalyticOnNhd ℂ g (closedBall 0 (R/2)) ∧ (∀ z∈closedBall 0 (R/2),‖deriv g z‖≤H/(R/2)) ∧
    ∀ x∈closedBall 0 (R/2),∀ y∈closedBall 0 (R/2),‖g y-g x‖≤H/(R/2)*‖y-x‖ := by
  have sub : closedBall (0:ℂ) (R/2)⊆closedBall 0 R := closedBall_subset_closedBall (half_le_self hR.le)
  have ha : AnalyticOnNhd ℂ g (closedBall 0 (R/2)) := fun z hz => (hall z (sub hz)).1
  have hb (z : ℂ) (hz : z∈closedBall 0 (R/2)) : ‖deriv g z‖≤H/(R/2) :=
    BoundaryJets.Tails.parameter_disk_deriv_bound (f:=g) (z:=0) (r:=R) (M:=H) hR
      (fun u hu => (hall u hu).1) (fun u hu => (hall u hu).2) hz
  exact ⟨ha,hb,fun x hx y hy => (convex_closedBall (0:ℂ) (R/2)).norm_image_sub_le_of_norm_deriv_le
    (fun u hu => (ha u hu).differentiableAt) hb hx hy⟩

set_option maxHeartbeats 520000 in
theorem physical_global_dispersion {s : ℕ} {F : Family s} (hF : Admissible F)
    {K : Set (Fin s→ℂ)} (hK : IsCompact K) (hsub : K⊆parameterSet F) :
    ∃ r>0,∃ C>0,∀ η∈K,∀ q : ℝ,|q|≤Real.pi →
      let g := fun z : ℂ => edgeDispersion (phase F) (fun t => F.chart t η) z (q:ℂ)
      AnalyticOnNhd ℂ g (closedBall 0 r) ∧ (∀ z∈closedBall 0 r,‖deriv g z‖≤C) ∧
        ∀ x∈closedBall 0 r,∀ y∈closedBall 0 r,‖g y-g x‖≤C*‖y-x‖ := by
  obtain ⟨b,hb,r₀,hr₀,hm⟩ := compact_chart_imaginary_margin hF hK hsub
  have hData := hF
  obtain ⟨_,_,_,_,_,hr,_,_,⟨M,hM⟩,_⟩ := hData
  obtain ⟨r₁,hr₁,d,hd,A,hA,hg⟩ := compact_angular_branch (admissible_phase_bounds hF).1 (admissible_phase_bounds hF).2 hb M
  let R := min r₁ (min (r₀/2) (F.radius/2))
  let r := R/2
  let H := |Real.log d|+|Real.log A|+Real.pi
  let C := H/r
  have hR : 0<R := lt_min hr₁ (lt_min (half_pos hr₀) (half_pos hr))
  have hr' : 0<r := half_pos hR
  have hH : 0<H := add_pos_of_nonneg_of_pos (add_nonneg (abs_nonneg _) (abs_nonneg _)) Real.pi_pos
  refine ⟨r,hr',C,div_pos hH hr',?_⟩
  intro η hη q hq
  let B := fun z : ℂ => F.chart z η
  let g := fun z : ℂ => edgeDispersion (phase F) B z (q:ℂ)
  have hdom (z : ℂ) (hz : z∈closedBall 0 R) : z∈ball 0 r₀ ∧ z∈ball 0 F.radius := by
    have h := min_le_right r₁ (min (r₀/2) (F.radius/2))
    exact ⟨closedBall_subset_ball ((h.trans (min_le_left _ _)).trans_lt (half_lt_self hr₀)) hz,
      closedBall_subset_ball ((h.trans (min_le_right _ _)).trans_lt (half_lt_self hr)) hz⟩
  have hall (z : ℂ) (hz : z∈closedBall 0 R) : AnalyticAt ℂ g z ∧ ‖g z‖≤H := by
    obtain ⟨h₁,h₂⟩ := hdom z hz
    have hB : AnalyticAt ℂ B z := by
      apply DifferentiableOn.analyticOnNhd (s:=ball (0:ℂ) F.radius) _ isOpen_ball z h₂
      exact fun _ hz => (chart_slice_differentiable hF (hsub hη) hz).differentiableWithinAt
    have hqt : (B z,q)∈coefficientAngleSet b M := ⟨⟨by simpa only [mem_closedBall,dist_zero_right] using hM z h₂ η (hsub hη),hm η hη z h₁⟩,abs_le.mp hq⟩
    have hz₁ : z∈closedBall (0:ℂ) r₁ := closedBall_subset_closedBall (min_le_left r₁ (min (r₀/2) (F.radius/2))) hz
    obtain ⟨hW,hi,hn⟩ := hg z (B z) q hz₁ hqt
    exact dispersion_on_temp_disk (φ:=phase F) (B:=B) (q:=q) (z:=z) hd hB hW hi hn
  exact half_disk_temperature_derivative (g:=g) hR hall

end
end LinIsing.UISDC.Negative
