import IsingCommon.ManuscriptContours
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Coordinatewise circle deformation on the true product Lebesgue torus. -/
noncomputable section
namespace LinIsing.ManuscriptContours
open Complex Real Set Metric MeasureTheory
open scoped Topology BigOperators

def angleBox (n : ℕ) : Set (Fin n → ℝ) := Icc (fun _ => -π) (fun _ => π)
def torusPoint {n : ℕ} (a θ : Fin n → ℝ) : Fin n → ℂ := fun j => circleMap 0 (a j) (θ j)
def shell (n : ℕ) (r R : ℝ) := {u : Fin n → ℂ | ∀ i, r≤‖u i‖ ∧ ‖u i‖≤R}

theorem angleBox_independent {m : ℕ} (p : Fin (m+1)) (G : (Fin (m+1)→ℝ)→ℂ) (hG : Continuous G) :
    (∫ θ in angleBox (m+1),G θ)=∫ q in angleBox m,∫ t in Icc (-π) π,G (p.insertNth t q) := by
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m+1) => ℝ) p).symm
  have hp : MeasurePreserving e := (volume_preserving_piFinSuccAbove (fun _ : Fin (m+1) => ℝ) p).symm _
  have happ (x : ℝ × (Fin m→ℝ)) : e x=p.insertNth x.1 x.2 := rfl
  have hpre : e ⁻¹' angleBox (m+1)=Icc (-π) π ×ˢ angleBox m := by
    ext x
    change e x ∈ angleBox (m+1) ↔ _
    rw [happ]
    simp only [angleBox,mem_Icc,Pi.le_def,Fin.forall_iff_succAbove p,Fin.insertNth_apply_same,
      Fin.insertNth_apply_succAbove,mem_prod]
    tauto
  let F := fun x : ℝ × (Fin m→ℝ) => G (p.insertNth x.1 x.2)
  have hF : Continuous F := hG.comp (continuous_fst.finInsertNth (A:=fun _ : Fin (m+1) => ℝ) p continuous_snd)
  have hi : IntegrableOn F (Icc (-π) π ×ˢ angleBox m) volume :=
    hF.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have ht := hp.setIntegral_preimage_emb e.measurableEmbedding G (angleBox (m+1))
  rw [hpre,Measure.volume_eq_prod] at ht
  rw [Measure.volume_eq_prod] at hi
  rw [←ht]
  change (∫ x in Icc (-π) π ×ˢ angleBox m,F x ∂volume.prod volume)=_
  rw [setIntegral_prod _ hi]
  rw [IntegrableOn,←Measure.prod_restrict] at hi
  exact integral_integral_swap hi

theorem torusPoint_insert {m : ℕ} (p : Fin (m+1)) (a : Fin (m+1)→ℝ) (q : Fin m→ℝ) (t : ℝ) :
    torusPoint a (p.insertNth t q)=p.insertNth (circleMap 0 (a p) t) (torusPoint (a ∘ p.succAbove) q) := by
  apply Fin.eq_insertNth_iff.mpr
  constructor
  · simp [torusPoint]
  · funext j
    simp [Fin.removeNth,torusPoint]

theorem circleMap_norm {r : ℝ} (hr : 0≤r) (t : ℝ) : ‖circleMap 0 r t‖=r := by
  simp [circleMap_zero,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr,Complex.norm_exp]

theorem torusPoint_shell {n : ℕ} {r R : ℝ} (hr : 0<r) {a : Fin n→ℝ}
    (ha : ∀ i,r≤a i ∧ a i≤R) (θ : Fin n→ℝ) : torusPoint a θ∈shell n r R := by
  intro i
  simpa [torusPoint,circleMap_norm (hr.le.trans (ha i).1)] using ha i

theorem coordinate_change {m : ℕ} (p : Fin (m+1)) {r R : ℝ} (hr : 0<r) {a b : Fin (m+1)→ℝ}
    (ha : ∀ i,r≤a i ∧ a i≤R) (hb : ∀ i,r≤b i ∧ b i≤R) (hp : a p≤b p)
    (he : ∀ j : Fin m,a (p.succAbove j)=b (p.succAbove j)) {F : (Fin (m+1)→ℂ)→ℂ}
    (hF : ContinuousOn F (shell (m+1) r R))
    (hd : ∀ q∈shell m r R,∀ z : ℂ,r≤‖z‖ → ‖z‖≤R → DifferentiableAt ℂ (fun v => F (p.insertNth v q)) z) :
    (∫ θ in angleBox (m+1),F (torusPoint b θ))=∫ θ in angleBox (m+1),F (torusPoint a θ) := by
  have hct {s : Fin (m+1)→ℝ} (hs : ∀ j,r≤s j ∧ s j≤R) : Continuous (fun θ => F (torusPoint s θ)) := by
    apply hF.comp_continuous _ (torusPoint_shell hr hs)
    unfold torusPoint
    fun_prop
  rw [angleBox_independent p _ (hct hb),angleBox_independent p _ (hct ha)]
  apply setIntegral_congr_fun isCompact_Icc.measurableSet
  intro q _
  simp_rw [torusPoint_insert]
  have eq : a ∘ p.succAbove=b ∘ p.succAbove := funext he
  rw [←eq]
  let u := torusPoint (a ∘ p.succAbove) q
  have hu : u∈shell m r R := torusPoint_shell hr (fun j => ha (p.succAbove j)) q
  have inc {z : ℂ} (hz : z∈closedBall 0 (b p) \ ball 0 (a p)) : p.insertNth z u∈shell (m+1) r R := by
    have hlow : a p≤‖z‖ := by simpa using hz.2
    have hhi : ‖z‖≤b p := by simpa using hz.1
    change ∀ i, r≤‖(p.insertNth z u : Fin (m+1)→ℂ) i‖ ∧ ‖(p.insertNth z u : Fin (m+1)→ℂ) i‖≤R
    rw [Fin.forall_iff_succAbove p]
    constructor
    · simpa using And.intro ((ha p).1.trans hlow) (hhi.trans (hb p).2)
    · intro j
      simpa using hu j
  rw [integral_Icc_eq_integral_Ioc,integral_Icc_eq_integral_Ioc]
  apply annular_angle_integral (f:=fun v : ℂ => F (p.insertNth v u)) (hr.trans_le (ha p).1) hp
  · exact hF.comp ((continuous_id.finInsertNth (A:=fun _ : Fin (m+1) => ℂ) p continuous_const).continuousOn) (fun _ => inc)
  · intro z hz
    have hlow : a p<‖z‖ := by simpa using hz.2
    have hhi : ‖z‖<b p := by simpa using hz.1
    exact hd u hu z ((ha p).1.trans hlow.le) (hhi.le.trans (hb p).2)

/-- Put one independent complex coordinate back into the given positions. -/
theorem insertion_differentiable {m : ℕ} (p : Fin (m+1)) (u : Fin m→ℂ) :
    Differentiable ℂ (fun z : ℂ => (p.insertNth z u : Fin (m+1)→ℂ)) := by
  apply differentiable_pi.mpr
  rw [Fin.forall_iff_succAbove p]
  constructor
  · simp only [Fin.insertNth_apply_same]
    fun_prop
  · intro i
    simp only [Fin.insertNth_apply_succAbove]
    exact differentiable_const _

theorem insertion_mem {m : ℕ} (p : Fin (m+1)) {r R : ℝ} {u : Fin m→ℂ} (hu : u∈shell m r R)
    {z : ℂ} (hz : r≤‖z‖ ∧ ‖z‖≤R) : p.insertNth z u∈shell (m+1) r R := by
  change ∀ i, r≤‖(p.insertNth z u : Fin (m+1)→ℂ) i‖ ∧ ‖(p.insertNth z u : Fin (m+1)→ℂ) i‖≤R
  rw [Fin.forall_iff_succAbove p]
  exact ⟨by simpa using hz,fun j => by simpa using hu j⟩

/-- All particle radii can be changed by successive Cauchy deformations
on genuine independent coordinates. The hypotheses are only on the shell. -/
theorem all_coordinate_change {n : ℕ} {r R : ℝ} (hr : 0<r) (hR : r≤R)
    {F : (Fin n→ℂ)→ℂ} (hd : ∀ u∈shell n r R,DifferentiableAt ℂ F u) :
    (∫ θ in angleBox n,F (torusPoint (fun _ => R) θ))=∫ θ in angleBox n,F (torusPoint (fun _ => r) θ) := by
  cases n with
  | zero =>
    have he : (fun _ : Fin 0 => R)=(fun _ => r) := funext Fin.elim0
    rw [he]
  | succ m =>
    let rad : Finset (Fin (m+1)) → Fin (m+1) → ℝ := fun s i => if i∈s then R else r
    have bound (s : Finset (Fin (m+1))) (i : Fin (m+1)) : r≤rad s i ∧ rad s i≤R := by
      dsimp only [rad]; split <;> simp_all
    have eq (s : Finset (Fin (m+1))) :
        (∫ θ in angleBox (m+1),F (torusPoint (rad s) θ))=∫ θ in angleBox (m+1),F (torusPoint (fun _ => r) θ) := by
      induction s using Finset.induction_on with
      | empty => simp [rad]
      | insert p s hp ih =>
        rw [←ih]
        apply coordinate_change p hr (bound s) (bound (insert p s))
        · simpa [rad,hp] using hR
        · intro j
          simp [rad,Fin.succAbove_ne]
        · exact fun u hu => (hd u hu).continuousAt.continuousWithinAt
        · intro u hu z hz hz'
          exact (hd _ (insertion_mem p hu ⟨hz,hz'⟩)).comp z (insertion_differentiable p u z)
    simpa [rad] using eq Finset.univ

end LinIsing.ManuscriptContours
