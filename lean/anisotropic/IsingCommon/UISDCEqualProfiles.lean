import IsingCommon.UISDCLineBoundary
import IsingCommon.UISDCLineInterior
import Mathlib.Analysis.SpecialFunctions.Arsinh

/-! The equal-ratio physical domains, their norm images and actual
hyperbolic sine fibers at the central strip. -/
noncomputable section
namespace LinIsing.UISDC.EqualRatio
open Set Filter Targets Lines
open scoped Topology

theorem one_profiles : profileP 1=Real.sinh ∧ profileQ 1=Real.sinh := by
  constructor <;> funext x <;> simp [profileP,profileQ,Real.tanh_eq_sinh_div_cosh,field]

theorem inverse_sinh : Function.invFun Real.sinh=Real.arsinh := by
  funext x
  apply Real.sinh_injective
  rw [Function.rightInverse_invFun Real.sinh_surjective,Real.sinh_arsinh]

theorem equal_profiles (b : ℝ) :
    highProfile 1 b=Real.arsinh (Real.cos b) ∧ lowProfile 1 b=Real.arsinh |Real.cos b| := by
  simp [highProfile,lowProfile,signedP,signedQ,one_profiles.1,one_profiles.2,inverse_sinh]

theorem equal_regions (t : ℂ) :
    (t∈sliceRegion .high 1 ↔ |t.im|<Real.pi/2 ∧ |t.re|<Real.arsinh (Real.cos t.im)) ∧
    (t∈sliceRegion .low 1 ↔ Real.arsinh |Real.cos t.im|<t.re) := by
  simp [sliceRegion,one_profiles.1,one_profiles.2,inverse_sinh]

theorem norm_sinh_radial (t : ℂ) :
    ‖Complex.sinh t‖^2=Real.sinh t.re^2+Real.sin t.im^2 := by
  rw [norm_sinh_sq,Real.cosh_sq]
  linarith only [Real.sin_sq_add_cos_sq t.im]

theorem norm_vs_cos (t : ℂ) :
    ‖Complex.sinh t‖^2-1=|Real.sinh t.re|^2-|Real.cos t.im|^2 := by
  rw [norm_sinh_sq,Real.cosh_sq,sq_abs,sq_abs]
  ring

theorem norm_domains (t : ℂ) :
    (t∈sliceRegion .high 1 ↔ |t.im|<Real.pi/2 ∧ ‖Complex.sinh t‖<1) ∧
    (t∈sliceRegion .low 1 ↔ 0<t.re ∧ 1<‖Complex.sinh t‖) := by
  obtain ⟨H,L⟩ := equal_regions t
  rw [H,L]
  have he := norm_vs_cos t
  constructor
  · apply and_congr_right
    intro hb
    have hc := Real.cos_pos_of_mem_Ioo (abs_lt.mp hb)
    rw [abs_of_pos hc] at he
    rw [←Real.sinh_lt_sinh,Real.sinh_arsinh,←Real.abs_sinh,
      ←sq_lt_sq₀ (abs_nonneg _) hc.le,←sq_lt_sq₀ (norm_nonneg _) zero_le_one]
    simpa only [one_pow] using (show |Real.sinh t.re|^2<Real.cos t.im^2 ↔ ‖Complex.sinh t‖^2<1 by constructor <;> intro h <;> linarith only [he,h])
  · constructor
    · intro ht
      have hr := (Real.arsinh_nonneg_iff.mpr (abs_nonneg _)).trans_lt ht
      have hs := (Real.sinh_lt_sinh.mpr ht)
      rw [Real.sinh_arsinh] at hs
      rw [abs_of_pos (Real.sinh_pos_iff.mpr hr)] at he
      have hq := sq_lt_sq₀ (abs_nonneg (Real.cos t.im)) (Real.sinh_pos_iff.mpr hr).le |>.mpr hs
      exact ⟨hr,lt_of_not_ge fun hn=>by nlinarith only [he,hq,sq_le_sq₀ (norm_nonneg _) zero_le_one |>.mpr hn]⟩
    · rintro ⟨hr,hn⟩
      rw [←Real.sinh_lt_sinh,Real.sinh_arsinh,←sq_lt_sq₀ (abs_nonneg _) (Real.sinh_pos_iff.mpr hr).le]
      rw [abs_of_pos (Real.sinh_pos_iff.mpr hr)] at he
      have hq := (sq_lt_sq₀ zero_le_one (norm_nonneg _)).mpr hn
      linarith only [he,hq]

theorem high_frontier_norm {t : ℂ} (ht : t∈frontier (sliceRegion .high 1)) : ‖Complex.sinh t‖=1 := by
  obtain ⟨hb,ha⟩ := (high_slice_frontier one_pos t).mp ht
  simp only [height,max_self,mul_one] at hb
  rw [(equal_profiles t.im).1] at ha
  have h := congrArg Real.sinh ha
  rw [←Real.abs_sinh,Real.sinh_arsinh] at h
  have he := norm_vs_cos t
  rw [abs_of_nonneg (Real.cos_nonneg_of_mem_Icc (abs_le.mp hb)),h] at he
  nlinarith only [he,norm_nonneg (Complex.sinh t)]

theorem exp_fibers_of_sinh {x y : ℂ} (h : Complex.sinh x=Complex.sinh y) :
    Complex.exp x=Complex.exp y ∨ Complex.exp (x+y)= -1 := by
  have hf : (Complex.exp x-Complex.exp y)*(Complex.exp x*Complex.exp y+1)=0 := by
    simp only [Complex.sinh,Complex.exp_neg] at h
    field_simp [Complex.exp_ne_zero] at h
    linear_combination h
  rcases mul_eq_zero.mp hf with H|H
  · exact Or.inl (sub_eq_zero.mp H)
  · exact Or.inr (Complex.exp_add x y ▸ eq_neg_of_add_eq_zero_left H)

theorem sinh_fibers {x y : ℂ} (h : Complex.sinh x=Complex.sinh y) :
    (∃ k : ℤ,x=y+(k:ℂ)*(2*Real.pi*Complex.I)) ∨
    (∃ k : ℤ,x= -y+(2*(k:ℂ)+1)*Real.pi*Complex.I) := by
  rcases exp_fibers_of_sinh h with H|H
  · exact Or.inl (Complex.exp_eq_exp_iff_exists_int.mp H)
  · rw [←Complex.exp_pi_mul_I] at H
    obtain ⟨k,hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp H
    exact Or.inr ⟨k,by linear_combination hk⟩

theorem sinh_inj_on_high : InjOn Complex.sinh (sliceRegion .high 1) := by
  intro x hx y hy h
  have bx := abs_lt.mp ((equal_regions x).1.mp hx).1
  have by' := abs_lt.mp ((equal_regions y).1.mp hy).1
  rcases exp_fibers_of_sinh h with H|H
  · exact Complex.exp_inj_of_neg_pi_lt_of_le_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) H
  · rw [←Complex.exp_pi_mul_I] at H
    have he := Complex.exp_inj_of_neg_pi_lt_of_le_pi (x:=x+y) (y:=(Real.pi:ℂ)*Complex.I)
      (by rw [Complex.add_im];linarith) (by rw [Complex.add_im];linarith)
      (by simp;linarith [Real.pi_pos]) (by simp) H
    have hi := congrArg Complex.im he
    simp only [Complex.add_im,Complex.mul_I_im,Complex.ofReal_re] at hi
    linarith

theorem cosh_ne_of_norm_sinh_ne {t : ℂ} (h : ‖Complex.sinh t‖≠1) : Complex.cosh t≠0 := by
  intro hz
  have hx := Complex.cosh_sq_sub_sinh_sq t
  rw [hz,zero_pow (by decide : 2≠0),zero_sub] at hx
  have H : Complex.sinh t^2= -1 := by linear_combination -hx
  have hh := congrArg (fun w : ℂ=>‖w‖) H
  simp only [norm_pow,norm_neg,norm_one] at hh
  exact h (by nlinarith only [hh,norm_nonneg (Complex.sinh t)])

end LinIsing.UISDC.EqualRatio
