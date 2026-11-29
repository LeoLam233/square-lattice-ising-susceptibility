import IsingCommon.UISDCProfiles
import IsingCommon.UISDCFrontier
import Mathlib.Analysis.Convex.Contractible

/-! Geometric contractions of the two explicit domains (381–410).  All
dilations act on the original four real coupling coordinates. -/
noncomputable section
namespace LinIsing.UISDC.DomainTopology
open Set Filter ContinuousMap
open scoped Topology

theorem z_continuous : Continuous z := by unfold z; fun_prop
theorem w_continuous : Continuous w := by unfold w; fun_prop

theorem real_tanh_continuous : Continuous Real.tanh :=
  continuous_iff_continuousAt.mpr fun x => (Profiles.tanh_hasDerivAt x).continuousAt

theorem high_open : IsOpen domainH := by
  unfold domainH
  apply IsOpen.inter
  · exact isOpen_lt (Complex.continuous_im.comp z_continuous).abs continuous_const
  apply IsOpen.inter
  · exact isOpen_lt (Complex.continuous_im.comp w_continuous).abs continuous_const
  apply IsOpen.inter
  · exact isOpen_lt ((Real.continuous_cosh.comp (Complex.continuous_re.comp z_continuous)).mul
      (real_tanh_continuous.comp (Complex.continuous_re.comp w_continuous).abs))
      (Real.continuous_cos.comp (Complex.continuous_im.comp z_continuous))
  · exact isOpen_lt ((Real.continuous_cosh.comp (Complex.continuous_re.comp w_continuous)).mul
      (real_tanh_continuous.comp (Complex.continuous_re.comp z_continuous).abs))
      (Real.continuous_cos.comp (Complex.continuous_im.comp w_continuous))

theorem low_open : IsOpen domainL := by
  unfold domainL
  apply IsOpen.inter
  · exact isOpen_lt continuous_const (Complex.continuous_re.comp z_continuous)
  apply IsOpen.inter
  · exact isOpen_lt continuous_const (Complex.continuous_re.comp w_continuous)
  apply IsOpen.inter
  · exact isOpen_lt (Real.continuous_cos.comp (Complex.continuous_im.comp z_continuous)).abs
      ((Real.continuous_cosh.comp (Complex.continuous_re.comp z_continuous)).mul
      (real_tanh_continuous.comp (Complex.continuous_re.comp w_continuous)))
  · exact isOpen_lt (Real.continuous_cos.comp (Complex.continuous_im.comp w_continuous)).abs
      ((Real.continuous_cosh.comp (Complex.continuous_re.comp w_continuous)).mul
      (real_tanh_continuous.comp (Complex.continuous_re.comp z_continuous)))

theorem scale_abs_le {t : ℝ} (ht : 0 ≤ t) (h₁ : t ≤ 1) (x : ℝ) : |t*x| ≤ |x| := by
  rw [abs_mul,abs_of_nonneg ht]
  exact (mul_le_mul_of_nonneg_right h₁ (abs_nonneg x)).trans_eq (one_mul _)

theorem cos_scale_ge {t y : ℝ} (ht : 0 ≤ t) (h₁ : t ≤ 1) (hy : |y| ≤ Real.pi) :
    Real.cos y ≤ Real.cos (t*y) := by
  rw [← Real.cos_abs y,← Real.cos_abs (t*y)]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) hy (scale_abs_le ht h₁ _)

private theorem tanh_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ Real.tanh x := by
  simpa only [Real.tanh_zero] using Profiles.tanh_strictMono.monotone hx

theorem scalar_high_profile {t x u y : ℝ} (ht : 0 ≤ t) (h₁ : t ≤ 1)
    (hy : |y| < Real.pi/2) (hp : Real.cosh x*Real.tanh |u| < Real.cos y) :
    Real.cosh (t*x)*Real.tanh |t*u| < Real.cos (t*y) := by
  have h : Real.cosh (t*x)*Real.tanh |t*u| ≤ Real.cosh x*Real.tanh |u| :=
    mul_le_mul (Real.cosh_le_cosh.mpr (scale_abs_le ht h₁ x))
    (Profiles.tanh_strictMono.monotone (scale_abs_le ht h₁ u))
    (tanh_nonneg (abs_nonneg _)) (Real.cosh_pos _).le
  exact h.trans_lt (hp.trans_le (cos_scale_ge ht h₁ (by linarith [Real.pi_pos])))

@[simp] theorem z_smul (t : ℝ) (K : Coupling) : z (t • K) = t • z K := by
  unfold z
  change _ * (t • K.1) = _
  rw [mul_smul_comm]

@[simp] theorem w_smul (t : ℝ) (K : Coupling) : w (t • K) = t • w K := by
  unfold w
  change _ * (t • K.2) = _
  rw [mul_smul_comm]

theorem zero_high : (0 : Coupling) ∈ domainH := by
  simp [domainH,z,w,Real.pi_pos]

theorem high_star : StarConvex ℝ (0 : Coupling) domainH := by
  intro K h a b ha hb hab
  have hb1 : b≤1 := by linarith
  rw [smul_zero,zero_add]
  change _ ∧ _ ∧ _ ∧ _
  simp only [z_smul,w_smul,Complex.smul_re,Complex.smul_im,smul_eq_mul]
  exact ⟨(scale_abs_le hb hb1 _).trans_lt h.1,(scale_abs_le hb hb1 _).trans_lt h.2.1,
    scalar_high_profile hb hb1 h.1 h.2.2.1,scalar_high_profile hb hb1 h.2.1 h.2.2.2⟩

theorem high_contractible : ContractibleSpace ↥domainH := high_star.contractibleSpace ⟨0,zero_high⟩

/-- The four coordinates are (real z, real w, imaginary z, imaginary w).
Division by two restores the temperature couplings used by the physical model. -/
def coords (x u y v : ℝ) : Coupling := ((⟨x,y⟩:ℂ)/2, (⟨u,v⟩:ℂ)/2)

@[simp] theorem coords_z (x u y v : ℝ) : z (coords x u y v) = ⟨x,y⟩ := by unfold z coords; ring
@[simp] theorem coords_w (x u y v : ℝ) : w (coords x u y v) = ⟨u,v⟩ := by unfold w coords; ring

theorem coords_original (K : Coupling) : coords (z K).re (w K).re (z K).im (w K).im = K := by
  unfold coords z w
  apply Prod.ext <;> change (_:ℂ)/2=_
  · change (2*K.1)/2=K.1; ring
  · change (2*K.2)/2=K.2; ring

theorem profile_monotone {x u x' u' : ℝ} (hx : 0≤x) (hu : 0≤u) (hx' : x≤x') (hu' : u≤u') :
    Real.cosh x * Real.tanh u ≤ Real.cosh x' * Real.tanh u' :=
  mul_le_mul (Real.cosh_le_cosh.mpr (by rwa [abs_of_nonneg hx,abs_of_nonneg (hx.trans hx')]))
    (Profiles.tanh_strictMono.monotone hu') (tanh_nonneg hu) (Real.cosh_pos _).le

theorem increase_low {K : Coupling} (h : K∈domainL) {x u : ℝ} (hx : (z K).re ≤ x)
    (hu : (w K).re ≤ u) : coords x u (z K).im (w K).im ∈ domainL := by
  simp only [domainL,Set.mem_ofPred_eq,coords_z,coords_w]
  exact ⟨h.1.trans_le hx,h.2.1.trans_le hu,h.2.2.1.trans_le
    (profile_monotone h.1.le h.2.1.le hx hu),h.2.2.2.trans_le
    (profile_monotone h.2.1.le h.1.le hu hx)⟩

theorem deep_low {x u : ℝ} (hx : 2≤x) (hu : 2≤u) (y v : ℝ) : coords x u y v ∈ domainL := by
  have h2 : (1:ℝ) < Real.sinh 2 := by linarith [Real.self_le_sinh_iff.mpr (show (0:ℝ)≤2 by norm_num)]
  have he : Real.cosh 2 * Real.tanh 2 = Real.sinh 2 := by
    rw [Real.tanh_eq_sinh_div_cosh, mul_comm, div_mul_cancel₀ _ (Real.cosh_pos _).ne']
  have hxy := profile_monotone (x:=2) (u:=2) (by norm_num) (by norm_num) hx hu
  have hyx := profile_monotone (x:=2) (u:=2) (by norm_num) (by norm_num) hu hx
  rw [he] at hxy hyx
  simp only [domainL,Set.mem_ofPred_eq,coords_z,coords_w]
  exact ⟨by linarith,by linarith,(abs_le.mpr ⟨Real.neg_one_le_cos _,Real.cos_le_one _⟩).trans_lt
    (h2.trans_le hxy),(abs_le.mpr ⟨Real.neg_one_le_cos _,Real.cos_le_one _⟩).trans_lt (h2.trans_le hyx)⟩

private theorem mk_eq (x y : ℝ) : (⟨x,y⟩:ℂ) = (x:ℂ)+(y:ℂ)*Complex.I := by
  apply Complex.ext <;> simp

private def raised (K : ↥domainL) : ↥domainL :=
  ⟨coords (max (z K).re 2) (max (w K).re 2) (z K).im (w K).im,
    increase_low K.prop (le_max_left _ _) (le_max_left _ _)⟩

private def settled (K : ↥domainL) : ↥domainL :=
  ⟨coords 2 2 (z K).im (w K).im, deep_low le_rfl le_rfl _ _⟩

private def deepPoint : ↥domainL := ⟨coords 2 2 0 0,deep_low le_rfl le_rfl _ _⟩

private def raiseMap : C(↥domainL, ↥domainL) where
  toFun := raised
  continuous_toFun := by apply Continuous.subtype_mk; unfold coords; simp only [mk_eq]; unfold z w; fun_prop

private def settleMap : C(↥domainL, ↥domainL) where
  toFun := settled
  continuous_toFun := by apply Continuous.subtype_mk; unfold coords; simp only [mk_eq]; unfold z w; fun_prop

private def raiseStage (t : unitInterval) (K : ↥domainL) : ↥domainL :=
  ⟨coords ((z K).re+t*(max (z K).re 2-(z K).re))
    ((w K).re+t*(max (w K).re 2-(w K).re)) (z K).im (w K).im,
    increase_low K.prop
      (le_add_of_nonneg_right (mul_nonneg t.2.1 (sub_nonneg.mpr (le_max_left _ _))))
      (le_add_of_nonneg_right (mul_nonneg t.2.1 (sub_nonneg.mpr (le_max_left _ _))))⟩

private def settleStage (t : unitInterval) (K : ↥domainL) : ↥domainL :=
  ⟨coords (2+(1-(t:ℝ))*(max (z K).re 2-2)) (2+(1-(t:ℝ))*(max (w K).re 2-2))
      (z K).im (w K).im,
    deep_low (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr t.2.2) (sub_nonneg.mpr (le_max_right _ _))))
      (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr t.2.2) (sub_nonneg.mpr (le_max_right _ _)))) _ _⟩

private def angleStage (t : unitInterval) (K : ↥domainL) : ↥domainL :=
  ⟨coords 2 2 ((1-(t:ℝ))*(z K).im) ((1-(t:ℝ))*(w K).im),
    deep_low le_rfl le_rfl _ _⟩

private def raising : (ContinuousMap.id ↥domainL).Homotopy raiseMap where
  toFun p := raiseStage p.1 p.2
  continuous_toFun := by apply Continuous.subtype_mk; unfold coords; simp only [mk_eq]; unfold z w; fun_prop
  map_zero_left K := Subtype.ext (by simpa [raiseStage] using coords_original K.val)
  map_one_left K := Subtype.ext (by change (raiseStage 1 K).val = (raised K).val; simp [raiseStage,raised])

private def settling : raiseMap.Homotopy settleMap where
  toFun p := settleStage p.1 p.2
  continuous_toFun := by apply Continuous.subtype_mk; unfold coords; simp only [mk_eq]; unfold z w; fun_prop
  map_zero_left K := Subtype.ext (by change (settleStage 0 K).val = (raised K).val; simp [settleStage,raised])
  map_one_left K := Subtype.ext (by change (settleStage 1 K).val = (settled K).val; simp [settleStage,settled])

private def zeroAngles : settleMap.Homotopy (ContinuousMap.const ↥domainL deepPoint) where
  toFun p := angleStage p.1 p.2
  continuous_toFun := by apply Continuous.subtype_mk; unfold coords; simp only [mk_eq]; unfold z w; fun_prop
  map_zero_left K := Subtype.ext (by change (angleStage 0 K).val = (settled K).val; simp [angleStage,settled])
  map_one_left K := Subtype.ext (by simp [angleStage,deepPoint])

/-- Increase real parts to max(x,R), lower them within the deep real
quadrant to (R,R), then collapse both imaginary parts there, R=2. -/
theorem low_contractible : ContractibleSpace ↥domainL :=
  (contractible_iff_id_nullhomotopic _).2 ⟨deepPoint,⟨(raising.trans settling).trans zeroAngles⟩⟩

end LinIsing.UISDC.DomainTopology
