import IsingCommon.ISOInteriorLift
import Mathlib.Analysis.Calculus.MeanValue

/-! Taylor's bound for the imaginary part along the actual vertical
angle segment. The vanishing second term comes from the real second
angular derivative. All estimates retain a uniform third derivative. -/
namespace LinIsing.ISO

noncomputable section
open Set Filter Complex Metric
open scoped Topology

private theorem interval_difference {f g : ℝ → ℝ} {M : ℝ} (hM : 0≤M)
    (hg : ∀ t∈Icc (0:ℝ) 1, HasDerivAt f (g t) t) (hB : ∀ t∈Icc (0:ℝ) 1, |g t|≤M) :
    ∀ t∈Icc (0:ℝ) 1, |f t-f 0|≤M := by
  intro t ht
  have h := norm_image_sub_le_of_norm_deriv_le_segment' (a:=(0:ℝ)) (b:=1)
    (fun t ht => (hg t ht).hasDerivWithinAt)
    (fun t ht => (show ‖g t‖≤M from hB _ (Ico_subset_Icc_self ht))) t ht
  simpa only [Real.norm_eq_abs,sub_zero] using h.trans (by nlinarith [mul_le_mul_of_nonneg_left ht.2 hM])

theorem third_jet_unit_bound {f g h j : ℝ → ℝ} {M : ℝ} (hM : 0≤M)
    (hf : ∀ t∈Icc (0:ℝ) 1, HasDerivAt f (g t) t)
    (hg : ∀ t∈Icc (0:ℝ) 1, HasDerivAt g (h t) t)
    (hh : ∀ t∈Icc (0:ℝ) 1, HasDerivAt h (j t) t)
    (hz : h 0=0) (hj : ∀ t∈Icc (0:ℝ) 1, |j t|≤M) :
    |f 1-f 0-g 0|≤M := by
  have hH : ∀ t∈Icc (0:ℝ) 1, |h t|≤M := by simpa [hz] using interval_difference hM hh hj
  have hG := interval_difference hM hg hH
  have hL (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
      HasDerivAt (fun t => f t-t*g 0) (g t-g 0) t := by
    simpa using (hf t ht).fun_sub ((hasDerivAt_id t).mul_const (g 0))
  have h := interval_difference hM hL hG (1:ℝ) (by simp)
  simpa [sub_sub_sub_comm,sub_right_comm] using h

theorem affine_angular_deriv {F : ℂ × ℂ → ℂ} {E r k : ℂ} {t : ℝ}
    (ha : AnalyticAt ℂ F (E,r+(t:ℂ)*k)) :
    HasDerivAt (fun s : ℝ => F (E,r+(s:ℂ)*k)) (angularPartial F (E,r+(t:ℂ)*k)*k) t := by
  have h : HasDerivAt (fun s : ℂ => r+s*k) k (t:ℂ) := by simpa using ((hasDerivAt_id (t:ℂ)).mul_const k).const_add r
  exact ((angularPartial_hasDerivAt ha).comp (t:ℂ) h).comp_ofReal

private theorem affine_angular_im_deriv {F : ℂ × ℂ → ℂ} {E r k : ℂ} {t : ℝ} (a : ℂ)
    (ha : AnalyticAt ℂ F (E,r+(t:ℂ)*k)) :
    HasDerivAt (fun s : ℝ => (a*F (E,r+(s:ℂ)*k)).im) ((a*k)*angularPartial F (E,r+(t:ℂ)*k)).im t := by
  have h := (affine_angular_deriv ha).const_mul a
  have hi := imCLM.hasFDerivAt.comp_hasDerivAt t h
  change HasDerivAt (fun s : ℝ => (a*F (E,r+(s:ℂ)*k)).im) (a*(angularPartial F (E,r+(t:ℂ)*k)*k)).im t at hi
  exact hi.congr_deriv (congrArg Complex.im (by ring))

theorem vertical_imaginary_cubic {x r s M : ℝ} (hx : 0<x) (h2 : x<2) (hr : |r|<endpointAngle x) (hM : 0≤M)
    (ha : ∀ t∈Icc (0:ℝ) 1, AnalyticAt ℂ liftedAngle ((x:ℂ),(r:ℂ)+(t:ℂ)*((s:ℂ)*I)))
    (hB : ∀ t∈Icc (0:ℝ) 1, ‖angularPartial (angularPartial (angularPartial liftedAngle)) ((x:ℂ),(r:ℂ)+(t:ℂ)*((s:ℂ)*I))‖≤M) :
    |(liftedAngle ((x:ℂ),(r:ℂ)+(s:ℂ)*I)).im-s*phaseSlope x r|≤M*|s|^3 := by
  let k : ℂ := (s:ℂ)*I
  let P := fun t : ℝ => ((x:ℂ),(r:ℂ)+(t:ℂ)*k)
  let f := fun t : ℝ => (liftedAngle (P t)).im
  let g := fun t : ℝ => (k*angularPartial liftedAngle (P t)).im
  let h := fun t : ℝ => ((k*k)*angularPartial (angularPartial liftedAngle) (P t)).im
  let j := fun t : ℝ => (((k*k)*k)*angularPartial (angularPartial (angularPartial liftedAngle)) (P t)).im
  have hF (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : HasDerivAt f (g t) t := by simpa [f,g,P,k] using affine_angular_im_deriv 1 (ha t ht)
  have hG (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : HasDerivAt g (h t) t := affine_angular_im_deriv k (angularPartial_analytic (ha t ht))
  have hH (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : HasDerivAt h (j t) t := affine_angular_im_deriv (k*k) (angularPartial_analytic (angularPartial_analytic (ha t ht)))
  have h₀ : h 0=0 := by simp [h,P,k,liftedAngle_second_jet hx h2 hr,mul_im,mul_re]
  have hJ (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : |j t|≤M*|s|^3 := by
    have hb := hB t ht
    calc |j t| ≤ ‖((k*k)*k)*angularPartial (angularPartial (angularPartial liftedAngle)) (P t)‖ := abs_im_le_norm _
         _ ≤ M*|s|^3 := by
           simp only [norm_mul,k,norm_I,Complex.norm_real,Real.norm_eq_abs,mul_one]
           dsimp [P,k]; nlinarith [mul_le_mul_of_nonneg_left hb (show 0≤|s|^3 by positivity)]
  have ht := third_jet_unit_bound (show 0≤M*|s|^3 by positivity) hF hG hH h₀ hJ
  simpa [f,g,P,k,liftedAngle_at_real hx h2 hr,liftedAngle_first_jet hx h2 hr,mul_im,mul_re] using ht

end
end LinIsing.ISO
