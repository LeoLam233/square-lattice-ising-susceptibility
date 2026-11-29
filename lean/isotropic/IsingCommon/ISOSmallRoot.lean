import IsingCommon.ISOSiteAnalytic
import IsingCommon.ISOSiteMajorant

/-! From the physical quadratic transfer equation, prove the uniform
small-coupling estimates implicit in ISO 221–224 for actual angles. -/
namespace LinIsing.ISO

noncomputable section
open Set Metric
open scoped Topology BigOperators

theorem energy_mem_slit {s : ℂ} (hs : s≠0) (hn : ‖s‖≠1) : energy s∈slitEnergySet := by
  by_contra! h
  change ¬((energy s).im≠0 ∨ 2 < abs (energy s).re) at h
  push Not at h
  let x := (energy s).re/2
  let q := Real.arccos x
  have hx : -1≤x ∧ x≤1 := by
    have h' := abs_le.mp h.2
    exact ⟨by dsimp [x]; linarith [h'.1],by dsimp [x]; linarith [h'.2]⟩
  have hc : Real.cos q=x := Real.cos_arccos hx.1 hx.2
  have he : energy s=2*(Real.cos q:ℂ) := by
    rw [hc]
    apply Complex.ext
    · simp [x]; ring
    · simpa using h.1
  let v := anglePoint (q:ℂ)
  have hv : solvesDispersion ((energy s)/2) v := by
    apply dispersion_of_sum (Complex.exp_ne_zero _)
    change anglePoint (q:ℂ)+(anglePoint (q:ℂ))⁻¹=2*(energy s/2)
    rw [anglePoint_trace,←Complex.ofReal_cos,←he]
    ring
  have hsr : solvesDispersion ((energy s)/2) s := dispersion_of_sum hs (by unfold energy; ring)
  have huv : ‖v‖=1 := by simp [v,anglePoint,Complex.norm_exp]
  rcases dispersion_roots hv hsr with hh|hh
  · exact hn (hh ▸ huv)
  · exact hn (by rw [hh,norm_inv,huv,inv_one])

theorem small_physical_root {s : ℂ} (hs : s≠0) (ht : ‖s‖≤1/8) (q : ℝ) :
    ‖angleRoot (energy s) q‖≤2*‖s‖ := by
  let c := Complex.cos (q:ℂ)
  let u := angleRoot (energy s) q
  have hE := energy_mem_slit hs (by linarith)
  have hW := energy_angle_offSegment hE q
  rw [Complex.ofReal_cos] at hW
  obtain ⟨hr,hin⟩ := diskRoot_spec hW
  change solvesDispersion (energy s-c) u at hr
  change ‖u‖<1 at hin
  have hc : ‖c‖≤1 := by rw [show c=((Real.cos q:ℝ):ℂ) by simp [c],Complex.norm_real,Real.norm_eq_abs]; exact Real.abs_cos_le_one q
  let D := (1:ℂ)+s^2-s*c
  have he : (2:ℂ)*u*D=s*(1+u^2) := by
    unfold solvesDispersion at hr
    dsimp only [energy] at hr
    dsimp [D]
    field_simp [hs] at hr
    linear_combination -hr
  have hA : ‖s^2-s*c‖≤‖s‖^2+‖s‖ :=
    (norm_sub_le _ _).trans (by rw [norm_pow,norm_mul]; exact add_le_add le_rfl (mul_le_of_le_one_right (norm_nonneg s) hc))
  have hL := norm_sub_norm_le (1:ℂ) (-(s^2-s*c))
  rw [norm_one,norm_neg,sub_neg_eq_add,show 1+(s^2-s*c)=D by dsimp [D]; ring] at hL
  have hD : 1/2≤‖D‖ := by nlinarith [norm_nonneg s]
  have hR : ‖1+u^2‖≤2 := (norm_add_le _ _).trans (by rw [norm_one,norm_pow]; nlinarith [norm_nonneg u])
  have he' := congrArg norm he
  simp only [norm_mul,Complex.norm_ofNat] at he'
  change ‖u‖≤_
  calc
    ‖u‖ ≤ 2*‖u‖*‖D‖ := by nlinarith [mul_nonneg (norm_nonneg u) (sub_nonneg.mpr hD)]
    _ = ‖s‖*‖1+u^2‖ := he'
    _ ≤ 2*‖s‖ := by simpa [mul_comm] using mul_le_mul_of_nonneg_left hR (norm_nonneg s)

theorem small_reciprocal_gap {t : ℝ} (ht : t≤1/8) {u v : ℂ} (hu : ‖u‖≤2*t) (hv : ‖v‖≤2*t) :
    1/2≤‖1-u*v‖ := by
  have hp : ‖u*v‖≤(2*t)*(2*t) := by rw [norm_mul]; exact mul_le_mul hu hv (norm_nonneg _) ((norm_nonneg _).trans hu)
  have h := norm_sub_norm_le (1:ℂ) (u*v)
  rw [norm_one] at h
  nlinarith [norm_nonneg u]

theorem small_oneBody {t : ℝ} (ht : t≤1/8) {u : ℂ} (hu : ‖u‖≤2*t) : ‖oneBody u‖≤8*t := by
  have hg := small_reciprocal_gap ht hu hu
  have hp : 0≤t := by linarith [norm_nonneg u]
  unfold oneBody
  rw [norm_div,norm_mul,Complex.norm_ofNat,pow_two]
  apply (div_le_iff₀ (by linarith : 0<‖1-u*u‖)).mpr
  nlinarith [mul_nonneg hp (sub_nonneg.mpr hg)]

theorem small_pairSquared {t : ℝ} (ht : t≤1/8) {u v z w : ℂ}
    (hu : ‖u‖≤2*t) (hv : ‖v‖≤2*t) (hz : ‖z‖=1) (hw : ‖w‖=1) :
    ‖pairSquared u v z w‖≤(8*t)^2 := by
  have hg := small_reciprocal_gap ht hu hv
  have hp : 0≤t := by linarith [norm_nonneg u]
  have hzw : ‖z-w‖≤2 := (norm_sub_le _ _).trans (by rw [hz,hw]; norm_num)
  have hquot : ‖z-w‖/‖1-u*v‖≤4 := (div_le_iff₀ (by linarith)).mpr (by linarith)
  have huv := mul_le_mul hu hv (norm_nonneg _) ((norm_nonneg _).trans hu)
  unfold pairSquared
  rw [norm_mul,norm_div,norm_neg,norm_mul,norm_mul,hz,hw,one_mul,div_one,norm_pow,norm_div]
  calc
    _ ≤ (2*t*(2*t))*4^2 := mul_le_mul huv (pow_le_pow_left₀ (by positivity) hquot 2) (by positivity) (by positivity)
    _ = _ := by ring

end
end LinIsing.ISO
