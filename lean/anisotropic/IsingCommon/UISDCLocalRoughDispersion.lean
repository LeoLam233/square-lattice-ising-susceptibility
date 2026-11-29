import IsingCommon.UISDCLocalScalarGerm
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! For every winding and every particle label, use the exact coordinate
ξ=1−cos δ. The real empirical average removes the linear deviations of
the physical arcosh branch. The variance estimates depend on the total
squared displacement, not on a chosen winding. -/
namespace LinIsing.UISDC.Negative
noncomputable section
open Set Filter Complex Metric
open scoped Topology BigOperators

def angleLoss (q : ℝ) := 1-Real.cos q

def meanLoss {n : ℕ} (q : Fin n→ℝ) := (∑ i,angleLoss (q i))/(n:ℝ)

def centeredLoss {n : ℕ} (q : Fin n→ℝ) (i : Fin n) : ℂ := ((angleLoss (q i)-meanLoss q:ℝ):ℂ)

def roughScalar {s : ℕ} (F : Family s) (η : Fin s→ℂ) (p : ℂ × ℂ) :=
  arcoshLift ((Real.cos (phase F):ℂ)+F.chart p.1 η*(p.1-p.2))

theorem rough_spectral_value {s : ℕ} (F : Family s) (η : Fin s→ℂ) (t : ℂ) (q : ℝ) :
    roughScalar F η (t,(angleLoss q:ℂ))=physicalScalar F η (t,(q:ℂ)) := by
  unfold roughScalar angleLoss physicalScalar edgeDispersion edgeSpectral
  push_cast
  congr 3
  ring

theorem rough_scalar_diagonal {s : ℕ} {F : Family s} (hF : Admissible F) (η : Fin s→ℂ) (t : ℂ) :
    roughScalar F η (t,t)=(phase F:ℂ)*I := by
  simp only [roughScalar,sub_self,mul_zero,add_zero]
  exact arcoshLift_at_angle (admissible_phase_bounds hF).1 (admissible_phase_bounds hF).2

theorem rough_scalar_origin {s : ℕ} {F : Family s} (hF : Admissible F) {η : Fin s→ℂ} (hη : η∈parameterSet F) :
    AnalyticAt ℂ (roughScalar F η) (0,0) ∧
      fderiv ℂ (roughScalar F η) (0,0) (1,0)=fderiv ℂ (physicalScalar F η) (0,0) (1,0) := by
  let B := fun z : ℂ => F.chart z η
  let b : ℂ := Real.cos (phase F)
  let W := fun p : ℂ × ℂ => b+B p.1*(p.1-p.2)
  have hW : AnalyticAt ℂ W (0,0) := analyticAt_const.add (((admissible_chart_analytic hF hη).comp_of_eq (f:=Prod.fst) analyticAt_fst rfl).mul
    (analyticAt_fst.sub analyticAt_snd))
  have he : W (0,0)=b := by simp [W]
  have ha : AnalyticAt ℂ (roughScalar F η) (0,0) := (arcoshLift_analytic_at_angle (admissible_phase_bounds hF).1 (admissible_phase_bounds hF).2).comp_of_eq hW he
  have hcol (g : ℂ × ℂ → ℂ) (hg : AnalyticAt ℂ g (0,0)) :
      HasDerivAt (fun z : ℂ => g (z,0)) (fderiv ℂ g (0,0) (1,0)) 0 := by
    let f := fun z : ℂ => (z,(0:ℂ))
    have hf : HasDerivAt f (1,0) 0 := (hasDerivAt_id' (0:ℂ)).prodMk (hasDerivAt_const 0 (0:ℂ))
    exact (show HasFDerivAt g (fderiv ℂ g (0,0)) (f 0) from hg.differentiableAt.hasFDerivAt).comp_hasDerivAt 0 hf
  have hc : (fun t : ℂ => roughScalar F η (t,0))=(fun t : ℂ => physicalScalar F η (t,0)) := by
    funext t
    simpa [angleLoss] using rough_spectral_value F η t 0
  have hR := hcol _ ha
  rw [hc] at hR
  exact ⟨ha,hR.unique (hcol _ (physical_scalar_origin hF hη).1)⟩

theorem angle_loss_bounds (x : ℝ) :
    0≤angleLoss x ∧ angleLoss x≤x^2/2 ∧ x^2/2-x^4/24≤angleLoss x := by
  refine ⟨sub_nonneg.mpr (Real.cos_le_one _),by unfold angleLoss;linarith only [Real.one_sub_sq_div_two_le_cos (x:=x)],?_⟩
  let u := x/2
  have h₁ := Real.abs_sub_sin_le u
  have h₂ : |u+Real.sin u|≤2*|u| := (abs_add_le _ _).trans (by linarith only [Real.abs_sin_le_abs (x:=u)])
  have h := mul_le_mul h₁ h₂ (abs_nonneg _) (by positivity)
  rw [←abs_mul,show (u-Real.sin u)*(u+Real.sin u)=u^2-(Real.sin u)^2 by ring] at h
  have h₀ := (le_abs_self _).trans h
  have he₁ : |u|^3/6*(2*|u|)=u^4/3 := by calc
    _=|u|^4/3 := by ring
    _=_ := by rw [Even.pow_abs (show Even 4 by decide)]
  rw [he₁] at h₀
  have he₂ : angleLoss x=2*Real.sin u^2 := by unfold angleLoss;rw [show x=2*u by dsimp [u];ring,Real.cos_two_mul_eq_one_sub];ring
  rw [he₂,show x=2*u by dsimp [u];ring]
  nlinarith only [h₀]

theorem loss_moment_bounds {n : ℕ} (hn : 0<n) (q : Fin n→ℝ) :
    let N := (n:ℝ)
    let S := ∑ i,q i^2
    let m := meanLoss q
    (∑ i,centeredLoss q i)=0 ∧ 0≤m ∧ m≤S/(2*N) ∧
    S/(2*N)-S^2/(24*N)≤m ∧ displacementSquare n (centeredLoss q)≤S^2/4 ∧
    (∀ i,angleLoss (q i)≤S/2) := by
  let N : ℝ := n
  let S := ∑ i,q i^2
  let m := meanLoss q
  have hp : 0<N := by dsimp only [N];exact_mod_cast hn
  have h0 : 0≤S := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have hsn : (∑ i,angleLoss (q i))=N*m := by dsimp only [m,meanLoss,N];field_simp
  have hQ (i : Fin n) : q i^2≤S := Finset.single_le_sum (fun k (_:k∈Finset.univ) => sq_nonneg (q k)) (Finset.mem_univ i)
  have h₁ (i : Fin n) : angleLoss (q i)≤S/2 := (angle_loss_bounds _).2.1.trans (div_le_div_of_nonneg_right (hQ i) (by norm_num))
  have h₂ : (∑ i,angleLoss (q i))≤S/2 := by
    have he := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => (angle_loss_bounds (q i)).2.1)
    rwa [←Finset.sum_div] at he
  have hm : 0≤m := div_nonneg (Finset.sum_nonneg (fun i _ => (angle_loss_bounds (q i)).1)) hp.le
  have hδ : (∑ i,(angleLoss (q i)-m))=0 := by
    rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,hsn];exact sub_self _
  have hQ4 : (∑ i,q i^4)≤S^2 := by
    calc _≤∑ i,S*q i^2 := Finset.sum_le_sum (fun i _ => by
      have hh := mul_le_mul_of_nonneg_right (hQ i) (sq_nonneg (q i));nlinarith only [hh])
         _=_ := by rw [←Finset.mul_sum];ring
  have h₃ := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => (angle_loss_bounds (q i)).2.2)
  rw [Finset.sum_sub_distrib,←Finset.sum_div,←Finset.sum_div,hsn] at h₃
  change S/2-(∑ i,q i^4)/24≤N*m at h₃
  have h4 : displacementSquare n (centeredLoss q)=(∑ i,(angleLoss (q i))^2)-N*m^2 := by
    have he (i : Fin n) : ‖centeredLoss q i‖^2=(angleLoss (q i))^2-2*m*angleLoss (q i)+m^2 := by
      rw [centeredLoss,Complex.norm_real,Real.norm_eq_abs,sq_abs];dsimp only [m];ring
    simp only [displacementSquare,he,Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,←Finset.mul_sum,hsn]
    dsimp only [N];ring
  have hsq : (∑ i,(angleLoss (q i))^2)≤S^2/4 := by
    calc _≤∑ i,S/2*angleLoss (q i) := Finset.sum_le_sum (fun i _ => by simpa only [sq] using mul_le_mul_of_nonneg_right (h₁ i) (angle_loss_bounds _).1)
         _=S/2*∑ i,angleLoss (q i) := (Finset.mul_sum ..).symm
         _≤S/2*(S/2) := mul_le_mul_of_nonneg_left h₂ (by positivity)
         _=_ := by ring
  refine ⟨?_,hm,?_,?_,?_,h₁⟩
  · change (∑ i,((angleLoss (q i)-m:ℝ):ℂ))=0
    rw [←Complex.ofReal_sum,hδ,Complex.ofReal_zero]
  · apply (le_div_iff₀ (by positivity : 0<2*N)).mpr
    rw [hsn] at h₂
    linarith only [h₂]
  · apply (mul_le_mul_iff_left₀ hp).mp
    field_simp [hp.ne']
    nlinarith only [h₃,hQ4]
  · rw [h4];nlinarith only [hsq,mul_nonneg hp.le (sq_nonneg m)]

end
end LinIsing.UISDC.Negative
