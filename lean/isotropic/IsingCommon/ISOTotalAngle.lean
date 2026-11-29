import IsingCommon.ISOSiteFourier
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod

/-! ISO 214–219: split off the last physical angle in product Lebesgue
measure and replace it, for each choice of the first N−1 angles, by the
total angle over one full periodic window. -/
namespace LinIsing.ISO

noncomputable section
open MeasureTheory Set Metric Filter Function
open scoped Topology BigOperators

def angleWindow : Set ℝ := Icc (-Real.pi) Real.pi

def totalAngleSection {m : ℕ} (a : Fin m → ℝ) (θ : ℝ) : Fin (m+1) → ℝ :=
  Fin.snoc a (θ-∑ j,a j)

theorem totalAngleSection_sum {m : ℕ} (a : Fin m → ℝ) (θ : ℝ) :
    (∑ i,totalAngleSection a θ i)=θ := by
  simp [totalAngleSection,Fin.sum_univ_castSucc]

theorem totalAngleSection_sign {m : ℕ} (σ : Sign) (a : Fin m → ℝ) :
    totalAngleSection a (signAngle σ)=constrainedAngles σ a := rfl

theorem totalAngleSection_continuous (m : ℕ) : Continuous (fun x : ℝ × (Fin m → ℝ) => totalAngleSection x.2 x.1) := by
  unfold totalAngleSection
  fun_prop

private theorem snoc_mem_cube {m : ℕ} (a : Fin m → ℝ) (t : ℝ) :
    Fin.snoc a t ∈ angularCube (m+1) ↔ t∈angleWindow ∧ a∈angularCube m := by
  simp only [angularCube,angleWindow,mem_univ_pi,Fin.forall_iff_castSucc,Fin.snoc_last,Fin.snoc_castSucc]

theorem cube_integral_last {m : ℕ} (G : (Fin (m+1) → ℝ) → ℂ) (hG : Continuous G) :
    (∫ q in angularCube (m+1), G q) = ∫ t in angleWindow, ∫ a in angularCube m, G (Fin.snoc a t) := by
  let e : ℝ × (Fin m → ℝ) ≃ᵐ (Fin (m+1) → ℝ) := (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) (Fin.last m)).symm
  have hp : MeasurePreserving e := (volume_preserving_piFinSuccAbove (fun _ : Fin (m+1) => ℝ) (Fin.last m)).symm _
  have happ (x : ℝ × (Fin m → ℝ)) : e x=Fin.snoc x.2 x.1 := by
    simp [e,MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv]
  have hpre : e ⁻¹' angularCube (m+1)=angleWindow ×ˢ angularCube m := by
    ext x
    change e x∈angularCube (m+1) ↔ x.1∈angleWindow ∧ x.2∈angularCube m
    rw [happ]
    exact snoc_mem_cube _ _
  have htr := hp.setIntegral_preimage_emb e.measurableEmbedding G (angularCube (m+1))
  rw [hpre,Measure.volume_eq_prod] at htr
  have hF : Continuous (fun x : ℝ × (Fin m → ℝ) => G (Fin.snoc x.2 x.1)) := by fun_prop
  have hi : IntegrableOn (fun x : ℝ × (Fin m → ℝ) => G (Fin.snoc x.2 x.1)) (angleWindow ×ˢ angularCube m) volume :=
    hF.continuousOn.integrableOn_compact (isCompact_Icc.prod (cube_compact m))
  rw [Measure.volume_eq_prod] at hi
  rw [← htr]
  simp_rw [happ]
  exact setIntegral_prod _ hi

theorem angle_window_periodic_shift {g : ℝ → ℂ} (hg : Periodic g (2*Real.pi)) (s : ℝ) :
    (∫ θ in angleWindow, g (θ-s))=∫ θ in angleWindow, g θ := by
  have hπ : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  unfold angleWindow
  rw [integral_Icc_eq_integral_Ioc,integral_Icc_eq_integral_Ioc,
    ←intervalIntegral.integral_of_le hπ,←intervalIntegral.integral_of_le hπ,intervalIntegral.integral_comp_sub_right]
  convert hg.intervalIntegral_add_eq (-Real.pi-s) (-Real.pi) using 2 <;> ring

private theorem cube_time_swap {m : ℕ} {G : ℝ × (Fin m → ℝ) → ℂ} (hG : Continuous G) :
    (∫ t in angleWindow, ∫ a in angularCube m, G (t,a)) = ∫ a in angularCube m, ∫ t in angleWindow, G (t,a) := by
  have hi : IntegrableOn G (angleWindow ×ˢ angularCube m) volume :=
    hG.continuousOn.integrableOn_compact (isCompact_Icc.prod (cube_compact m))
  rw [Measure.volume_eq_prod,IntegrableOn,←Measure.prod_restrict] at hi
  exact integral_integral_swap hi

theorem physical_total_angle_integral {m : ℕ} (G : (Fin (m+1) → ℝ) → ℂ) (hG : Continuous G)
    (hperiod : ∀ a : Fin m → ℝ, Periodic (fun t => G (Fin.snoc a t)) (2*Real.pi)) :
    (∫ q in angularCube (m+1), G q) = ∫ θ in angleWindow, ∫ a in angularCube m, G (totalAngleSection a θ) := by
  have hsn : Continuous (fun x : ℝ × (Fin m → ℝ) => G (Fin.snoc x.2 x.1)) := by fun_prop
  have hsh : Continuous (fun x : ℝ × (Fin m → ℝ) => G (totalAngleSection x.2 x.1)) := hG.comp (totalAngleSection_continuous m)
  rw [cube_integral_last G hG,cube_time_swap hsn,cube_time_swap hsh]
  exact setIntegral_congr_fun (cube_compact m).measurableSet (fun a _ => (angle_window_periodic_shift (hperiod a) (∑ i,a i)).symm)

theorem totalAngleMarginal_continuous {m : ℕ} {G : (Fin (m+1) → ℝ) → ℂ} (hG : Continuous G) :
    Continuous (fun θ : ℝ => ∫ a in angularCube m, G (totalAngleSection a θ)) :=
  continuous_parametric_integral_of_continuous (f := fun θ a => G (totalAngleSection a θ)) (hG.comp (totalAngleSection_continuous m)) (cube_compact m)

end
end LinIsing.ISO
