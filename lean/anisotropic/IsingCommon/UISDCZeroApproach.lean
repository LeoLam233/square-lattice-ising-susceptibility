import IsingCommon.UISDCEqualSignDomains

/-! Approaching a zero of either endpoint factor from an equal-sign region.
The corner where a vanishing hyperbolic sine and cosine coincide is included. -/
noncomputable section
namespace LinIsing.UISDC.WholeSpectrum
open Set Real Filter
open scoped Topology

def grow (x t : ℝ) := if x<0 then x-t else x+t

@[fun_prop] theorem grow_continuous (x : ℝ) : Continuous (grow x) := by
  unfold grow
  by_cases h : x<0 <;> simp only [h,↓reduceIte] <;> fun_prop

@[simp] theorem grow_zero (x : ℝ) : grow x 0=x := by simp [grow]
theorem abs_grow (x : ℝ) {t : ℝ} (ht : 0≤t) : |grow x t|=|x|+t := by
  by_cases h : x<0
  · rw [grow,ite_eq_left h,abs_of_neg h,abs_of_neg (by linarith)]
    ring
  · rw [grow,ite_eq_right h,abs_of_nonneg (le_of_not_gt h),abs_of_nonneg (by linarith)]

theorem threshold_growth (x u : ℝ) {t : ℝ} (ht : 0<t) :
    threshold x u<threshold (grow x t) (grow u t) := by
  have gx : cosh x≤cosh (grow x t) := cosh_le_cosh.mpr (by rw [abs_grow _ ht.le];linarith)
  have gu : tanh |u|<tanh |grow u t| := Profiles.tanh_strictMono (by rw [abs_grow _ ht.le];linarith)
  have pos : 0≤tanh |u| := by simpa only [tanh_zero] using Profiles.tanh_strictMono.monotone (abs_nonneg u)
  exact (mul_le_mul_of_nonneg_right gx pos).trans_lt (mul_lt_mul_of_pos_left gu (cosh_pos _))

theorem path_in_complement {c : ℝ→Coupling} (hc : Continuous c) {K : Coupling} (he : c 0=K)
    (ho : ∀ᶠ t in 𝓝[>] (0:ℝ),0<F₁ (c t)*F₂ (c t)) : K∈closure spectrumᶜ := by
  rw [←he]
  apply mem_closure_of_tendsto (b:=𝓝[>] (0:ℝ)) (hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  exact ho.mono (fun t h hs => h.not_ge ((spectrum_iff_nonpositive _).mp hs))

theorem approach_both_nonpositive (x y u v : ℝ) (h₁ : factor x u y≤0) (h₂ : factor u x v≤0) :
    point x y u v∈closure spectrumᶜ := by
  let c := fun t : ℝ => point (grow x t) y (grow u t) v
  have hc : Continuous c := by unfold c point;fun_prop (disch:=apply grow_continuous)
  apply path_in_complement hc (by simp [c])
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with t ht
  have ht' : 0<t := ht
  have h1 := le_of_not_gt (fun h=>(h₁.not_gt ((factor_pos _ _ _).mpr h)))
  have h2 := le_of_not_gt (fun h=>(h₂.not_gt ((factor_pos _ _ _).mpr h)))
  have hA := (factor_neg (grow x t) (grow u t) y).mpr (h1.trans_lt (threshold_growth x u ht'))
  have hB := (factor_neg (grow u t) (grow x t) v).mpr (h2.trans_lt (threshold_growth u x ht'))
  simpa only [F₁,F₂,c,z_point,w_point,coordinates_re,coordinates_im,factor] using (show 0<factor (grow x t) (grow u t) y*factor (grow u t) (grow x t) v from mul_pos_of_neg_of_neg hA hB)

theorem approach_zero_positive (x y u v : ℝ) (h₁ : factor x u y=0) (h₂ : 0<factor u x v) :
    point x y u v∈closure spectrumᶜ := by
  have eqv := (factor_eq_zero _ _ _).mp h₁
  by_cases hu : u=0
  · subst u
    have cy : cos y=0 := abs_eq_zero.mp (by simpa [threshold] using eqv)
    have sy : sin y≠0 := by
      intro hs
      have := sin_sq_add_cos_sq y
      rw [hs,cy] at this
      norm_num at this
    let c := fun t : ℝ=> point x (y+t) 0 v
    apply path_in_complement (c:=c) (by unfold c point;fun_prop) (by simp [c])
    filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ)),mem_nhdsWithin_of_mem_nhds
      (Iio_mem_nhds pi_pos)] with t ht hl
    have sn := sin_pos_of_pos_of_lt_pi ht hl
    have nz : cos (y+t)≠0 := by rw [cos_add,cy,zero_mul,zero_sub];exact neg_ne_zero.mpr (mul_ne_zero sy sn.ne')
    have hA := (factor_pos x 0 (y+t)).mpr (by simpa [threshold] using (abs_pos.mpr nz))
    simpa only [F₁,F₂,c,z_point,w_point,coordinates_re,coordinates_im,factor] using mul_pos hA h₂
  · let c := fun t : ℝ=> point x y ((1-t)*u) v
    have hc : Continuous (fun t : ℝ=>factor ((1-t)*u) x v) := by unfold factor;fun_prop
    have hpos : ∀ᶠ t in 𝓝 (0:ℝ),0<factor ((1-t)*u) x v :=
      hc.continuousAt.tendsto.eventually_const_lt (by simpa using h₂)
    apply path_in_complement (c:=c) (by unfold c point;fun_prop) (by simp [c])
    filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ)),
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (0:ℝ)<1 by norm_num)),
      mem_nhdsWithin_of_mem_nhds hpos] with t ht hl hp
    have hh : |(1-t)*u| < |u| := by
      rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr (le_of_lt hl))]
      exact mul_lt_of_lt_one_left (abs_pos.mpr hu) (sub_lt_self _ ht)
    have e := mul_lt_mul_of_pos_left (Profiles.tanh_strictMono hh) (cosh_pos x)
    have hA := (factor_pos x ((1-t)*u) y).mpr (e.trans_eq eqv.symm)
    simpa only [F₁,F₂,c,z_point,w_point,coordinates_re,coordinates_im,factor] using mul_pos hA hp
end LinIsing.UISDC.WholeSpectrum
