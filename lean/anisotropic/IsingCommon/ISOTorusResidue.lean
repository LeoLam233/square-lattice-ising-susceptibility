import IsingCommon.ISOCircleAverage

/-! Repeated evaluation of the N genuine W-variable simple residues in
the double angular cube, ISO 195–198. The spectator is any holomorphic
function on the full inner polydisc; in the physical application it is
the complete Cauchy pair product. -/
namespace LinIsing.ISO

noncomputable section
open Complex Set Metric
open scoped Topology BigOperators

def closedAnglePolydisc (n : ℕ) (ρ : ℝ) : Set (Fin n → ℂ) := {v | ∀ i, ‖v i‖≤ρ}

theorem snoc_mem_polydisc {n : ℕ} {ρ : ℝ} {v : Fin n → ℂ} {w : ℂ} :
    Fin.snoc v w∈closedAnglePolydisc (n+1) ρ ↔ v∈closedAnglePolydisc n ρ ∧ ‖w‖≤ρ := by
  simp only [closedAnglePolydisc,mem_ofPred_eq,Fin.forall_iff_castSucc,Fin.snoc_last,Fin.snoc_castSucc]
  tauto

theorem snoc_analytic_left {n : ℕ} (v : Fin n → ℂ) (w : ℂ) :
    AnalyticAt ℂ (fun z : Fin n → ℂ => (Fin.snoc z w : Fin (n+1) → ℂ)) v := by
  apply AnalyticAt.pi
  intro i
  cases i using Fin.lastCases with
  | last => simpa only [Fin.snoc_last] using (analyticAt_const : AnalyticAt ℂ (fun _ => w) v)
  | cast j =>
    simp only [Fin.snoc_castSucc]
    exact (ContinuousLinearMap.proj j : (Fin n → ℂ) →L[ℂ] ℂ).analyticAt v

theorem snoc_analytic_right {n : ℕ} (v : Fin n → ℂ) (w : ℂ) :
    AnalyticAt ℂ (fun z : ℂ => (Fin.snoc v z : Fin (n+1) → ℂ)) w := by
  apply AnalyticAt.pi
  intro i
  cases i using Fin.lastCases with
  | last =>
    simp only [Fin.snoc_last]
    exact analyticAt_id
  | cast j => simpa only [Fin.snoc_castSucc] using (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ => v j) w)

theorem torusMean_mul_right {n : ℕ} (ρ : ℝ) (G : (Fin n → ℂ) → ℂ) (c : ℂ) :
    torusMean ρ (fun v => G v*c) = torusMean ρ G*c := by
  unfold torusMean
  rw [MeasureTheory.integral_mul_const,mul_assoc]

theorem inner_energy_ne_circle {W u v : ℂ} (hs : solvesDispersion W u) {ρ : ℝ}
    (huρ : ‖u‖<ρ) (hρ : ρ≤1) (hv : ‖v‖=ρ) : reciprocalEnergy W v≠0 := by
  have hρp := (norm_nonneg _).trans_lt huρ
  have hvn : v≠0 := norm_pos_iff.mp (hv ▸ hρp)
  have hnu := norm_pos_iff.mpr (dispersion_ne_zero hs)
  have houter : 1<‖u⁻¹‖ := by rw [norm_inv]; exact (one_lt_inv₀ hnu).mpr (huρ.trans_le hρ)
  have h₁ : v-u≠0 := by intro h; rw [sub_eq_zero.mp h] at hv; linarith
  have h₂ : v-u⁻¹≠0 := by intro h; rw [sub_eq_zero.mp h] at hv; linarith
  intro hz
  have h := inner_quadratic_factor hs hvn
  rw [hz,mul_zero] at h
  exact (div_ne_zero (mul_ne_zero (neg_ne_zero.mpr h₁) h₂) (by norm_num)) h.symm

theorem torus_physical_residues {ρ : ℝ} (hρp : 0<ρ) (hρ : ρ≤1) (A : ℕ) (n : ℕ) :
    ∀ (W u : Fin n → ℂ), (∀ i, solvesDispersion (W i) (u i)) → (∀ i, ‖u i‖<ρ) →
      ∀ G : (Fin n → ℂ) → ℂ, AnalyticOnNhd ℂ G (closedAnglePolydisc n ρ) →
      torusMean ρ (fun v => G v*∏ i,v i^A/reciprocalEnergy (W i) (v i)) =
        G u * ∏ i,(u i)^A*oneBody (u i) := by
  induction n with
  | zero =>
    intro W u _ _ G _
    rw [torusMean_zero]
    simp [Subsingleton.elim (0:Fin 0 → ℂ) u]
  | succ n ih =>
    intro W u hs hu G hG
    let j := Fin.last n
    let K := fun (i : Fin (n+1)) (z : ℂ) => z^A/reciprocalEnergy (W i) z
    let d := fun i : Fin (n+1) => u i^A * oneBody (u i)
    let u' := fun i : Fin n => u i.castSucc
    let R := ∏ i : Fin n,d i.castSucc
    let F := fun v : Fin (n+1) → ℂ => G v*∏ i,K i (v i)
    have hcircle : Continuous (fun a : Fin (n+1) → ℝ => fun i => siteCirclePoint ρ (a i)) := by
      unfold siteCirclePoint anglePoint
      fun_prop
    have hzin (a : Fin (n+1) → ℝ) : (fun i => siteCirclePoint ρ (a i))∈closedAnglePolydisc (n+1) ρ :=
      fun i => (norm_siteCirclePoint hρp.le (a i)).le
    have hGc : Continuous (fun a : Fin (n+1) → ℝ => G (fun i => siteCirclePoint ρ (a i))) :=
      continuous_iff_continuousAt.mpr fun a => (hG _ (hzin a)).continuousAt.comp hcircle.continuousAt
    have hKc (i : Fin (n+1)) : Continuous (fun a : Fin (n+1) → ℝ => K i (siteCirclePoint ρ (a i))) := by
      let z := fun a : Fin (n+1) → ℝ => siteCirclePoint ρ (a i)
      have hz : Continuous z := (continuous_apply i).comp hcircle
      have hz0 (a) : z a≠0 := norm_pos_iff.mp (by rw [show ‖z a‖=ρ from norm_siteCirclePoint hρp.le _]; exact hρp)
      have hE : Continuous (fun a => reciprocalEnergy (W i) (z a)) :=
        continuous_const.sub ((hz.add (hz.inv₀ hz0)).div_const 2)
      exact (hz.pow A).div hE (fun a => inner_energy_ne_circle (hs i) (hu i) hρ (norm_siteCirclePoint hρp.le (a i)))
    have hFc : Continuous (fun a : Fin (n+1) → ℝ => F (fun i => siteCirclePoint ρ (a i))) :=
      hGc.mul (continuous_finsetProd _ (fun i _ => hKc i))
    have hrestr (w : ℂ) (hw : ‖w‖≤ρ) : AnalyticOnNhd ℂ (fun z : Fin n → ℂ => G (Fin.snoc z w)) (closedAnglePolydisc n ρ) :=
      by
        intro z hz
        let f := fun y : Fin n → ℂ => (Fin.snoc y w : Fin (n+1) → ℂ)
        exact (hG (f z) (snoc_mem_polydisc.mpr ⟨hz,hw⟩)).comp (f:=f) (snoc_analytic_left z w)
    have hinner (w : ℂ) (hw : ‖w‖≤ρ) : torusMean ρ (fun v : Fin n → ℂ => F (Fin.snoc v w)) =
        w^A*(G (Fin.snoc u' w)*R)/reciprocalEnergy (W j) w := by
      have hsplit : (fun v : Fin n → ℂ => F (Fin.snoc v w)) =
          fun v => (G (Fin.snoc v w)*∏ i : Fin n,K i.castSucc (v i))*K j w := by
        funext v
        simp [F,j,Fin.prod_univ_castSucc,mul_assoc]
      rw [hsplit,torusMean_mul_right]
      have hIH := ih (fun i => W i.castSucc) u' (fun i => hs i.castSucc) (fun i => hu i.castSucc) _ (hrestr w hw)
      change torusMean ρ (fun v => G (Fin.snoc v w)*∏ i : Fin n,K i.castSucc (v i))=G (Fin.snoc u' w)*R at hIH
      rw [hIH]; dsimp [K]; ring
    have hu' : u'∈closedAnglePolydisc n ρ := fun i => (hu i.castSucc).le
    have hlast : AnalyticOnNhd ℂ (fun w => G (Fin.snoc u' w)*R) (Metric.closedBall 0 ρ) := by
      intro w hw
      let f := fun v : ℂ => (Fin.snoc u' v : Fin (n+1) → ℂ)
      have hGw := hG (f w) (snoc_mem_polydisc.mpr ⟨hu',by simpa using hw⟩)
      exact (hGw.comp (f:=f) (snoc_analytic_right u' w)).mul analyticAt_const
    change torusMean ρ F=_
    rw [torusMean_snoc ρ F hFc]
    calc
      _ = Real.circleAverage (fun w => w^A*(G (Fin.snoc u' w)*R)/reciprocalEnergy (W j) w) 0 ρ :=
        Real.circleAverage_congr_sphere (fun w hw => hinner w (by simpa [abs_of_pos hρp] using (sphere_subset_closedBall hw)))
      _ = _ := by
        rw [residue_circleMean (hs j) (hu j) hρ A _ hlast,Fin.prod_univ_castSucc]
        have hsn : Fin.snoc u' (u j)=u := Fin.snoc_init_self u
        rw [hsn]
        dsimp [R,d,j]
        ring

end
end LinIsing.ISO
