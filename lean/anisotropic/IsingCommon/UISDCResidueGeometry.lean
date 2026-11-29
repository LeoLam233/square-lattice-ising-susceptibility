import IsingCommon.UISDCPhysicalContours
import IsingCommon.ISODoubleGeometry
import IsingCommon.ISOAlgebra
import IsingCommon.ISORawPair

/-! The common inner radius, all simple physical poles and the removable
outer-pair expression for arbitrary positive anisotropy in §4. -/
noncomputable section
namespace LinIsing.UISDC.PhysicalResidues
open Complex Real Set Metric

def transferW (C B z : ℂ) : ℂ := C-B*ISO.spectralTrace z

def innerRoot (C B z : ℂ) : ℂ := ISO.diskRoot (transferW C B z)

def filledPair (B u v z w : ℂ) : ℂ := B*ISO.pairSquared u v z w

/-- Version on a physical fiber, before specializing to any unit angle.
It displays the filled expression through every possible reflected pair. -/
theorem weighted_pair_factor {C B u v z w : ℂ}
    (hu : ISO.solvesDispersion (transferW C B z) u)
    (hv : ISO.solvesDispersion (transferW C B w) v)
    (hz : z≠0) (hw : w≠0) (hU : 1-u*v≠0) (hZ : 1-z*w≠0) :
    filledPair B u v z w=pairH z w*pairH u v := by
  have hsum : (u+u⁻¹)+B*(z+z⁻¹)=(v+v⁻¹)+B*(w+w⁻¹) := by
    rw [ISO.dispersion_sum hu,ISO.dispersion_sum hv]
    unfold transferW ISO.spectralTrace
    ring
  have hg : (u-v)*(1-u*v)*(z*w)= -B*(z-w)*(1-z*w)*(u*v) := by
    field_simp [ISO.dispersion_ne_zero hu,ISO.dispersion_ne_zero hv,hz,hw] at hsum
    linear_combination -hsum
  unfold filledPair ISO.pairSquared pairH
  field_simp [hz,hw,hZ,hU]
  linear_combination -(z-w)*hg

theorem filled_pair_analytic {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {u v z w : X→ℂ} {x : X} (B : ℂ) (hu : AnalyticAt ℂ u x) (hv : AnalyticAt ℂ v x)
    (hz : AnalyticAt ℂ z x) (hw : AnalyticAt ℂ w x) (hz₀ : z x≠0) (hw₀ : w x≠0)
    (hgap : 1-u x*v x≠0) : AnalyticAt ℂ (fun t => filledPair B (u t) (v t) (z t) (w t)) x :=
  analyticAt_const.mul (ISO.canceled_pair_analyticAt hu hv hz hw hz₀ hw₀ hgap)

theorem filled_pair_angular (B : ℂ) {u v : ℂ} (q r : ℝ) :
    filledPair B u v (ISO.anglePoint (q:ℂ)) (ISO.anglePoint (r:ℂ))=B*Angular.pair q r u v := by
  have hs := ISO.sine_half_difference (q:ℂ) (r:ℂ)
  have hsin : (Real.sin ((q-r)/2):ℂ)=Complex.sin (((q:ℂ)-(r:ℂ))/2) := by push_cast; rfl
  have hq : ISO.anglePoint (q:ℂ)≠0 := Complex.exp_ne_zero _
  have hr : ISO.anglePoint (r:ℂ)≠0 := Complex.exp_ne_zero _
  unfold filledPair ISO.pairSquared Angular.pair
  by_cases hU : 1-u*v=0
  · simp [hU]
  rw [hsin]
  rw [show 4*u*v*Complex.sin (((q:ℂ)-(r:ℂ))/2)^2=u*v*(4*Complex.sin (((q:ℂ)-(r:ℂ))/2)^2) by ring,hs]
  field_simp [hq,hr,hU]

def annularGap (C B r : ℝ) : Prop := 0<r ∧ r<1 ∧ (1+B)*((r+r⁻¹)/2)<C

theorem common_radius {C B : ℝ} (hB : 0<B) (hC : 1+B<C) : ∃ r,annularGap C B r := by
  have hp : 0<1+B := by linarith
  have hC' := hp.trans hC
  let r := (1+B)/C
  have hr : 0<r := div_pos hp hC'
  have h1 : r<1 := (div_lt_one hC').mpr hC
  have hfrac : ((1+B)*r⁻¹)=C := by dsimp [r];field_simp [hp.ne',hC'.ne']
  have hlo : r<r⁻¹ := h1.trans ((one_lt_inv₀ hr).mpr h1)
  refine ⟨r,hr,h1,?_⟩
  linarith [mul_lt_mul_of_pos_left hlo hp]

theorem annulus_energy_real_part {C B r : ℝ} (hB : 0<B) (hr : annularGap C B r)
    {z : ℂ} (hz : r≤‖z‖) (hz1 : ‖z‖≤1) :
    (r+r⁻¹)/2 < (transferW C B z).re := by
  have htr := (Complex.re_le_norm (ISO.spectralTrace z)).trans (ISO.trace_norm_annulus hr.1 hz hz1)
  have hproducts := mul_le_mul_of_nonneg_left htr hB.le
  unfold transferW
  simp only [Complex.sub_re,Complex.ofReal_re,Complex.mul_re,Complex.ofReal_im,zero_mul,sub_zero]
  linarith [hr.2.2]

theorem annulus_root_inside {C B r : ℝ} (hB : 0<B) (hr : annularGap C B r)
    {z : ℂ} (hz : r≤‖z‖) (hz1 : ‖z‖≤1) :
    ISO.offSegment (transferW C B z) ∧ ISO.solvesDispersion (transferW C B z) (innerRoot C B z) ∧
      ‖innerRoot C B z‖<r := by
  have hW := annulus_energy_real_part hB hr hz hz1
  have htr := ISO.reciprocal_radial_monotone (t:=1) hr.1 hr.2.1.le le_rfl
  simp only [inv_one] at htr
  have hoff : ISO.offSegment (transferW C B z) := Or.inr ((show 1<(transferW C B z).re by linarith).trans_le (le_abs_self _))
  obtain ⟨hs,hu⟩ := ISO.diskRoot_spec hoff
  refine ⟨hoff,hs,?_⟩
  by_contra! bad
  have htrace := ISO.trace_norm_annulus hr.1 bad hu.le
  have he : ISO.spectralTrace (innerRoot C B z)=transferW C B z := by
    unfold ISO.spectralTrace innerRoot
    rw [ISO.dispersion_sum hs]
    ring
  rw [he] at htrace
  linarith [Complex.re_le_norm (transferW C B z)]

theorem inner_root_angular {C B r : ℝ} (hB : 0<B) (hr : annularGap C B r) (q : ℝ) :
    innerRoot C B (ISO.anglePoint (q:ℂ)) = Angular.root ((C:ℂ)-(B:ℂ)*(Real.cos q:ℂ)) := by
  have hz : ‖ISO.anglePoint (q:ℂ)‖=1 := by simp [ISO.anglePoint,Complex.norm_exp]
  have hw : transferW C B (ISO.anglePoint (q:ℂ))=(C:ℂ)-B*(Real.cos q:ℂ) := by
    unfold transferW ISO.spectralTrace
    rw [ISO.anglePoint_trace]
    push_cast
    ring
  obtain ⟨_,hs,hu⟩ := annulus_root_inside hB hr (z:=ISO.anglePoint (q:ℂ)) (hz ▸ hr.2.1.le) hz.le
  apply Eq.symm
  apply Angular.root_of_decaying _ (hu.trans hr.2.1)
  rw [←hw]
  exact hs

theorem inner_root_analytic {C B r : ℝ} (hB : 0<B) (hr : annularGap C B r)
    {z : ℂ} (hz : r≤‖z‖) (hz1 : ‖z‖≤1) : AnalyticAt ℂ (innerRoot C B) z := by
  have htrace : AnalyticAt ℂ ISO.spectralTrace z :=
    (analyticAt_id.add (analyticAt_id.inv (norm_pos_iff.mp (hr.1.trans_le hz)))).div_const
  exact (ISO.diskRoot_analytic_offSegment (annulus_root_inside hB hr hz hz1).1).comp
    (f:=transferW C B) (analyticAt_const.sub (analyticAt_const.mul htrace))

def realS (x : ℝ) := Real.sinh (2*x)
def realA (x y : ℝ) := Real.cosh (2*x)*Real.cosh (2*y)
def realC (x y : ℝ) := realA x y/realS x

theorem physical_parameters (phase : Phase) {x y : ℝ} (h : realPhase phase x y) :
    0<realS x ∧ 0<External.realB x y ∧ 1+External.realB x y<realC x y := by
  have hx : 0<realS x := Real.sinh_pos_iff.mpr (by linarith [h.1])
  have hy : 0<realS y := Real.sinh_pos_iff.mpr (by linarith [h.2.1])
  have hW := External.realW_gt_one phase h 0
  unfold External.realW at hW
  rw [Real.cos_zero,mul_one] at hW
  change 1<(realA x y-realS y)/realS x at hW
  refine ⟨hx,div_pos hy hx,?_⟩
  change 1+realS y/realS x<realA x y/realS x
  rw [sub_div] at hW
  linarith

theorem real_dispersion (x y : ℝ) (v w' : ℂ) :
    dispersion ((x:ℂ),(y:ℂ)) v w' =
      (realA x y:ℂ)-(realS x:ℂ)*ISO.spectralTrace v-(realS y:ℂ)*ISO.spectralTrace w' := by
  unfold dispersion A S T z w realA realS ISO.spectralTrace
  push_cast
  ring

theorem dispersion_normalized {x y : ℝ} (hx : 0<realS x) (v w' : ℂ) :
    dispersion ((x:ℂ),(y:ℂ)) v w'=(realS x:ℂ)*(transferW (realC x y) (External.realB x y) w'-ISO.spectralTrace v) := by
  rw [real_dispersion]
  unfold transferW realC External.realB
  change _=(realS x:ℂ)*(((realA x y/realS x:ℝ):ℂ)-((realS y/realS x:ℝ):ℂ)*_ - _)
  push_cast
  field_simp [show (realS x:ℂ)≠0 by exact_mod_cast hx.ne']
  ring

theorem physical_safe_radius {x y r : ℝ} (hx : 0<realS x) (hB : 0<External.realB x y)
    (hr : annularGap (realC x y) (External.realB x y) r) : safeRadius ((x:ℂ),(y:ℂ)) r := by
  refine ⟨hr.1,hr.2.1,?_⟩
  intro v w' hv hv1 hw hw1
  rw [dispersion_normalized hx]
  apply mul_ne_zero (by exact_mod_cast hx.ne')
  apply sub_ne_zero.mpr
  intro he
  have hRe := annulus_energy_real_part hB hr hw hw1
  rw [he] at hRe
  linarith [(Complex.re_le_norm (ISO.spectralTrace v)).trans (ISO.trace_norm_annulus hr.1 hv hv1)]

end LinIsing.UISDC.PhysicalResidues
