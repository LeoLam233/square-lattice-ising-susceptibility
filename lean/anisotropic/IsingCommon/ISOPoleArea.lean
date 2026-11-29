import IsingCommon.ISOAngularPoles
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Group.Integral

/-! The angular row's true two-dimensional simple-pole area integral and
its uniform bound after arbitrary complex translations, ISO 164–176. -/
namespace LinIsing.ISO

noncomputable section
open MeasureTheory Set Metric Filter
open scoped Topology BigOperators

theorem inverseNorm_disk_integrable (r : ℝ) :
    IntegrableOn (fun z : ℂ => ‖z‖⁻¹) (ball 0 r) volume := by
  rw [integrableOn_fun_norm_addHaar volume (f := fun x : ℝ => x⁻¹)]
  have h1 : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioo 0 r) volume := integrableOn_const measure_Ioo_lt_top.ne
  apply h1.congr_fun _ measurableSet_Ioo
  intro x hx
  simp [Complex.finrank_real_complex,smul_eq_mul,hx.1.ne']

theorem inverseNorm_disk_area {r : ℝ} (hr : 0 ≤ r) :
    (∫ z in ball (0 : ℂ) r, ‖z‖⁻¹) = 2*Real.pi*r := by
  let f := (Iio r).indicator (fun a : ℝ => a⁻¹)
  have hfun : (ball (0 : ℂ) r).indicator (fun z : ℂ => ‖z‖⁻¹) = fun z => f ‖z‖ := by
    funext z
    by_cases hz : ‖z‖ < r <;> simp [f,Set.indicator,mem_ball,dist_zero_right,hz]
  have hrr : (∫ y in Ioi (0 : ℝ), y^(Module.finrank ℝ ℂ-1) • f y) = r := by
    have he : ∀ y ∈ Ioi (0 : ℝ), y^(Module.finrank ℝ ℂ-1) • f y = (Iio r).indicator (fun _ => (1:ℝ)) y := by
      intro y hy
      by_cases h : y < r <;> simp [f,Set.indicator,h,smul_eq_mul,hy.out.ne']
    rw [setIntegral_congr_fun measurableSet_Ioi he,setIntegral_indicator measurableSet_Iio]
    change (∫ _x in Ioo (0:ℝ) r, (1:ℝ))=r
    rw [setIntegral_const,smul_eq_mul,mul_one,Real.volume_real_Ioo_of_le hr,sub_zero]
  have hvol : (volume : Measure ℂ).real (ball 0 1) = Real.pi := by
    simp [Measure.real,Complex.volume_ball]
  rw [← integral_indicator measurableSet_ball,hfun,integral_fun_norm_addHaar volume f,hrr,hvol]
  simp [two_mul,add_mul]

theorem shift_integrable {w : ℂ} (r : ℝ) : IntegrableOn (fun t : ℂ => ‖t-w‖⁻¹) (ball w r) volume := by
  let T := fun z : ℂ => z + (-w)
  have hp : MeasurePreserving T (volume : Measure ℂ) volume := measurePreserving_add_right volume (-w)
  have he : MeasurableEmbedding T := (Homeomorph.addRight (-w)).measurableEmbedding
  have hset : T ⁻¹' ball 0 r = ball w r := by ext z; simp [T,mem_ball,dist_eq_norm,sub_eq_add_neg]
  have hint := (hp.integrableOn_comp_preimage he (f := fun z : ℂ => ‖z‖⁻¹) (s := ball 0 r)).mpr (inverseNorm_disk_integrable r)
  simpa only [hset,Function.comp_def,T,sub_eq_add_neg] using hint

theorem shifted_inverseNorm_disk_area (w : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    (∫ z in ball w r, ‖z-w‖⁻¹) = 2*Real.pi*r := by
  let T := fun z : ℂ => z + (-w)
  have hp : MeasurePreserving T (volume : Measure ℂ) volume := measurePreserving_add_right volume (-w)
  have he : MeasurableEmbedding T := (Homeomorph.addRight (-w)).measurableEmbedding
  have hset : T ⁻¹' ball 0 r = ball w r := by ext z; simp [T,mem_ball,dist_eq_norm,sub_eq_add_neg]
  have hh := hp.setIntegral_preimage_emb he (fun z : ℂ => ‖z‖⁻¹) (ball 0 r)
  rw [hset] at hh
  exact hh.trans (inverseNorm_disk_area hr)

theorem pole_in_double_disk_area {r : ℝ} (hr : 0 < r) {w : ℂ} (hw : ‖w‖ < 2*r) :
    IntegrableOn (fun t : ℂ => ‖t-w‖⁻¹) (ball 0 r) volume ∧
    (∫ t in ball (0 : ℂ) r, ‖t-w‖⁻¹) ≤ 6*Real.pi*r := by
  have hs : ball 0 r ⊆ ball w (3*r) := by
    intro z hz
    rw [mem_ball,dist_eq_norm]
    have hzn : ‖z‖ < r := by simpa using hz
    exact (norm_sub_le _ _).trans_lt (by linarith)
  refine ⟨(shift_integrable (w := w) (3*r)).mono_set hs, ?_⟩
  calc
    _ ≤ ∫ t in ball w (3*r), ‖t-w‖⁻¹ := setIntegral_mono_set (shift_integrable _) (Eventually.of_forall fun _ => inv_nonneg.mpr (norm_nonneg _)) (ae_of_all _ (fun _ h => hs h))
    _ = _ := by rw [shifted_inverseNorm_disk_area w (by positivity)]; ring

end
end LinIsing.ISO
