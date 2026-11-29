import IsingCommon.ISOContourGap
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.Calculus.MeanValue

/-! The bounded logarithmic derivative of the actual fixed-contour
transfer root controls its relative norm on a small energy disk.
Normalize the local logarithm by u at the center to avoid branch
choices for its argument along the energy segment. -/
namespace LinIsing.ISO
noncomputable section
open Set Filter Complex Metric
open scoped Topology

def transferLogDerivative (p : ℂ × ℂ) : ℂ := fderiv ℂ transferAt p (1,0)/transferAt p

theorem transferAt_ne_zero (p : ℂ × ℂ) : transferAt p≠0 := dispersion_ne_zero (sheetRoot_solves _)

theorem transferLogDerivative_analytic {p : ℂ × ℂ} (hp : p∈transferDomain) : AnalyticAt ℂ transferLogDerivative p := by
  have hA := transferAt_analytic hp
  let L := ContinuousLinearMap.apply ℂ ℂ ((1,0):ℂ × ℂ)
  have hV := (L.analyticAt _).comp (f:=fun z : ℂ × ℂ => fderiv ℂ transferAt z) hA.fderiv
  exact hV.div hA (transferAt_ne_zero p)

theorem log_norm_hasDerivAt {f : ℝ → ℂ} {f' : ℂ} {t : ℝ} (hf : HasDerivAt f f' t) (hh : f t≠0) :
    HasDerivAt (fun s => Real.log ‖f s‖) (f'/f t).re t := by
  have hu : f t/f t∈slitPlane := by rw [div_self hh]; simp
  have hd := (hf.div_const (f t)).clog_real hu
  have hRe := reCLM.hasFDerivAt.comp_hasDerivAt t hd
  change HasDerivAt (fun s => (log (f s/f t)).re) ((f'/f t)/(f t/f t)).re t at hRe
  rw [div_self hh,div_one] at hRe
  have h := hRe.add_const (Real.log ‖f t‖)
  apply h.congr_of_eventuallyEq
  filter_upwards [hf.continuousAt.eventually_ne hh] with s hs
  rw [log_re,norm_div,Real.log_div (norm_ne_zero_iff.mpr hs) (norm_ne_zero_iff.mpr hh)]
  ring

theorem transfer_log_energy_line {E q η : ℂ} {t : ℝ} (hp : (E+(t:ℂ)*η,q)∈transferDomain) :
    HasDerivAt (fun s : ℝ => Real.log ‖transferAt (E+(s:ℂ)*η,q)‖) (transferLogDerivative (E+(t:ℂ)*η,q)*η).re t := by
  let w := E+(t:ℂ)*η
  let p := (w,q)
  have hd : HasFDerivAt transferAt (fderiv ℂ transferAt p) p := (transferAt_analytic hp).differentiableAt.hasFDerivAt
  have hin : HasDerivAt (fun z : ℂ => (z,q)) ((1,0):ℂ × ℂ) w := (hasDerivAt_id w).prodMk (hasDerivAt_const _ _)
  have h1 : HasDerivAt (fun z : ℂ => transferAt (z,q)) (fderiv ℂ transferAt p (1,0)) w :=
    hd.comp_hasDerivAt (f:=fun z : ℂ => (z,q)) w hin
  have h2 : HasDerivAt (fun z : ℂ => E+z*η) η (t:ℂ) := by simpa using ((hasDerivAt_id (t:ℂ)).mul_const η).const_add E
  have hc : HasDerivAt (fun s : ℂ => transferAt (E+s*η,q)) (fderiv ℂ transferAt p (1,0)*η) (t:ℂ) :=
    h1.comp (h₂:=fun z : ℂ => transferAt (z,q)) (h:=fun s : ℂ => E+s*η) (t:ℂ) h2
  have h := log_norm_hasDerivAt (f:=fun s : ℝ => transferAt (E+(s:ℂ)*η,q)) hc.comp_ofReal (transferAt_ne_zero p)
  refine h.congr_deriv ?_
  apply congrArg Complex.re; change (_*η)/transferAt p=_/transferAt p*η; ring

theorem relative_transfer_bound {E q η : ℂ} {M : ℝ}
    (h : ∀ t∈Icc (0:ℝ) 1, (E+(t:ℂ)*η,q)∈transferDomain ∧ ‖transferLogDerivative (E+(t:ℂ)*η,q)‖≤M) :
    ‖transferAt (E+η,q)‖ ≤ Real.exp (M*‖η‖)*‖transferAt (E,q)‖ := by
  let f := fun t : ℝ => Real.log ‖transferAt (E+(t:ℂ)*η,q)‖
  have hf (t : ℝ) (ht : t∈Icc (0:ℝ) 1) := (transfer_log_energy_line (h t ht).1).hasDerivWithinAt (s:=Icc (0:ℝ) 1)
  have hB (t : ℝ) (ht : t∈Ico (0:ℝ) 1) :
      ‖(transferLogDerivative (E+(t:ℂ)*η,q)*η).re‖≤M*‖η‖ := by
    calc ‖(transferLogDerivative (E+(t:ℂ)*η,q)*η).re‖ ≤ ‖transferLogDerivative (E+(t:ℂ)*η,q)*η‖ := abs_re_le_norm _
         _≤M*‖η‖ := by rw [norm_mul]; exact mul_le_mul_of_nonneg_right (h t (Ico_subset_Icc_self ht)).2 (norm_nonneg _)
  have hdiff := norm_image_sub_le_of_norm_deriv_le_segment_01' (f:=f) hf hB
  have hle := (le_abs_self (f 1-f 0)).trans (show |f 1-f 0|≤M*‖η‖ from hdiff)
  have hlogs : Real.log ‖transferAt (E+η,q)‖ ≤ M*‖η‖+Real.log ‖transferAt (E,q)‖ := by
    simpa [f,sub_le_iff_le_add] using hle
  have hpos (p : ℂ × ℂ) : 0<‖transferAt p‖ := norm_pos_iff.mpr (transferAt_ne_zero p)
  simpa only [Real.exp_log (hpos _),Real.exp_add] using Real.exp_le_exp.mpr hlogs

theorem graph_tube_transfer_bounds {K : Set GraphBase} (hK : IsCompact K) (hA : ∀ p∈K,graphBaseAdmitted p) :
    ∃ ε>0, ∀ v : ℝ, 0<v → v≤ε → ∃ ρ>0, ∃ M>0, ∀ p∈K, ∀ z : ℂ × ℂ, dist z (graphEnergyAngle v p)≤ρ →
      z∈transferDomain ∧ ‖transferLogDerivative z‖≤M ∧ ‖oneBody (transferAt z)‖≤M := by
  obtain ⟨ε,hε,_,hG⟩ := physical_contour_gaps hK hA
  refine ⟨ε,hε,?_⟩
  intro v hv hvε
  obtain ⟨ρ,hρ,d,hd,hgap⟩ := hG v hv hvε
  let S := graphEnergyAngle v '' K
  let T := (fun t : (ℂ × ℂ) × (ℂ × ℂ) => t.1+t.2) '' (S ×ˢ closedBall (0:ℂ × ℂ) ρ)
  have hS : IsCompact S := hK.image_of_continuousOn (fun p hp => (graphEnergyAngle_continuousAt v (hA p hp)).continuousWithinAt)
  have hT : IsCompact T := (hS.prod (isCompact_closedBall _ _)).image (by fun_prop)
  have hmem (z : ℂ × ℂ) : z∈T ↔ ∃ p∈K,dist z (graphEnergyAngle v p)≤ρ := by
    constructor
    · rintro ⟨⟨_,t⟩,⟨⟨p,hp,rfl⟩,ht⟩,rfl⟩
      exact ⟨p,hp,by simpa [dist_eq_norm] using ht⟩
    · rintro ⟨p,hp,hz⟩; exact ⟨(graphEnergyAngle v p,z-graphEnergyAngle v p),⟨⟨p,hp,rfl⟩,by simpa [mem_closedBall,dist_eq_norm] using hz⟩,by simp⟩
  have hTU {z : ℂ × ℂ} (hz : z∈T) : z∈transferDomain ∧ 1-(transferAt z)^2≠0 := by
    obtain ⟨p,hp,hz⟩ := (hmem z).mp hz
    have g := hgap p hp p hp z z hz hz
    exact ⟨g.1,norm_pos_iff.mp (hd.trans_le g.2.1)⟩
  obtain ⟨B,hB⟩ := hT.bddAbove_image (f:=fun z => ‖transferLogDerivative z‖)
    (fun _ h => (transferLogDerivative_analytic (hTU h).1).continuousAt.norm.continuousWithinAt)
  have hbody {z : ℂ × ℂ} (hz : z∈T) : ContinuousAt (fun p => oneBody (transferAt p)) z := by
    have hu := (transferAt_analytic (hTU hz).1).continuousAt
    exact (continuousAt_const.mul hu).div (continuousAt_const.sub (hu.pow 2)) (hTU hz).2
  obtain ⟨D,hD⟩ := hT.bddAbove_image (f:=fun z => ‖oneBody (transferAt z)‖) (fun _ hz => (hbody hz).norm.continuousWithinAt)
  let M := max 1 (max B D)
  refine ⟨ρ,hρ,M,lt_of_lt_of_le zero_lt_one (le_max_left _ _),?_⟩
  intro p hp z hz
  have hZ := (hmem z).mpr ⟨p,hp,hz⟩
  exact ⟨(hTU hZ).1,(hB ⟨z,hZ,rfl⟩).trans ((le_max_left B D).trans (le_max_right _ _)),
    (hD ⟨z,hZ,rfl⟩).trans ((le_max_right B D).trans (le_max_right _ _))⟩

end
end LinIsing.ISO
