import IsingCommon.ISOOuterKernel
import IsingCommon.ISOTorusAnnulus

/-! Original two-family site contour, ISO 187–201. Integrate out every
inner root, identify its uncanceled pair on the original radius, expand
every remaining circle using the canceled analytic kernel, and recover
the actual unit-circle coefficient with its factorial normalization. -/
namespace LinIsing.ISO

noncomputable section
open MeasureTheory Set
open scoped Topology BigOperators

def siteDoubleSpectator {n : ℕ} (B : ℕ) (w v : Fin n → ℂ) : ℂ :=
  pairProduct (fun i j => pairH (v i) (v j)) *
    (pairProduct (fun i j => pairH (w i) (w j)) * ∏ i,w i^B)

theorem doubleDensity_factor {n : ℕ} (A B : ℕ) (E : ℂ) (v w : Fin n → ℂ) :
    doubleDensity A B E v w=siteDoubleSpectator B w v*∏ i,v i^A/reciprocalEnergy (E-spectralTrace (w i)) (v i) := by
  unfold doubleDensity siteDoubleSpectator
  rw [pairProduct_mul]
  have h (i : Fin n) : v i^A*w i^B/(E-spectralTrace (v i)-spectralTrace (w i)) =
      (w i)^B*(v i^A/reciprocalEnergy (E-spectralTrace (w i)) (v i)) := by
    unfold reciprocalEnergy
    change _=w i^B*(v i^A/(E-spectralTrace (w i)-spectralTrace (v i)))
    rw [show E-spectralTrace (v i)-spectralTrace (w i)=E-spectralTrace (w i)-spectralTrace (v i) by ring]
    ring
  simp_rw [h]
  rw [Finset.prod_mul_distrib]
  ring

theorem doubleSpectator_analytic {n : ℕ} (B : ℕ) (w : Fin n → ℂ) {ρ : ℝ} (h1 : ρ<1) :
    AnalyticOnNhd ℂ (siteDoubleSpectator B w) (closedAnglePolydisc n ρ) := by
  intro v hv
  have hz (i : Fin n) : AnalyticAt ℂ (fun z : Fin n → ℂ => z i) v :=
    (ContinuousLinearMap.proj i : (Fin n → ℂ) →L[ℂ] ℂ).analyticAt v
  unfold siteDoubleSpectator pairProduct
  apply AnalyticAt.mul _ analyticAt_const
  apply Finset.analyticAt_fun_prod
  intro j _
  apply Finset.analyticAt_fun_prod
  intro i _
  let a : Fin n := ⟨i.val,i.isLt.trans j.isLt⟩
  exact ((hz a).sub (hz j)).div (analyticAt_const.sub ((hz a).mul (hz j))) (reciprocal_gap_in_disk ((hv a).trans_lt h1) ((hv j).trans_lt h1))

theorem physical_double_residues {n : ℕ} (A B : ℕ) {E ρ : ℝ} (hρ : 0<ρ) (h1 : ρ<1)
    (hE : ρ+ρ⁻¹<E) (w : Fin n → ℂ) (hw : ∀ i, ‖w i‖=ρ) :
    torusMean ρ (fun v => doubleDensity A B E v w)=siteOuterDensity A B E w := by
  let W := fun i => (E:ℂ)-spectralTrace (w i)
  let u := fun i => annulusRoot E (w i)
  have hr (i) := annulusRoot_spec hρ h1 hE (hw i).ge ((hw i).le.trans h1.le)
  simp_rw [doubleDensity_factor]
  rw [torus_physical_residues hρ h1.le A n W u (fun i => (hr i).1) (fun i => (hr i).2) _ (doubleSpectator_analytic B w h1)]
  have hp (i j : Fin n) : pairSquared (u i) (u j) (w i) (w j) = pairH (u i) (u j)*pairH (w i) (w j) :=
    (outer_pair_inner_circle hρ h1 hE (hw i) (hw j)).symm
  unfold siteDoubleSpectator siteOuterDensity
  change _=pairProduct (fun i j => pairSquared (u i) (u j) (w i) (w j))*∏ i,u i^A*w i^B*oneBody (u i)
  simp_rw [hp]
  simp only [pairProduct_mul,Finset.prod_mul_distrib]
  ring

theorem angular_double_continuous {n : ℕ} (A B : ℕ) {E ρ : ℝ} (hρ : 0<ρ) (h1 : ρ<1) (hE : ρ+ρ⁻¹<E) :
    Continuous (fun x : (Fin n → ℝ) × (Fin n → ℝ) => doubleDensity A B E
      (fun i => siteCirclePoint ρ (x.1 i)) (fun i => siteCirclePoint ρ (x.2 i))) := by
  let X := (Fin n → ℝ) × (Fin n → ℝ)
  let v := fun (i : Fin n) (x : X) => siteCirclePoint ρ (x.1 i)
  let w := fun (i : Fin n) (x : X) => siteCirclePoint ρ (x.2 i)
  have hv (i) : Continuous (v i) := by unfold v X siteCirclePoint anglePoint; fun_prop
  have hw (i) : Continuous (w i) := by unfold w X siteCirclePoint anglePoint; fun_prop
  have hvn (i) (x : X) : ‖v i x‖=ρ := norm_siteCirclePoint hρ.le _
  have hwn (i) (x : X) : ‖w i x‖=ρ := norm_siteCirclePoint hρ.le _
  have tr (f : X → ℂ) (hf : Continuous f) (hn : ∀ x,‖f x‖=ρ) : Continuous (fun x => spectralTrace (f x)) :=
    (hf.add (hf.inv₀ (fun x => norm_pos_iff.mp (hn x ▸ hρ)))).div_const 2
  have ph (f g : X → ℂ) (hf : Continuous f) (hg : Continuous g) (hn : ∀ x,‖f x‖=ρ) (hm : ∀ x,‖g x‖=ρ) :
      Continuous (fun x => pairH (f x) (g x)) :=
    (hf.sub hg).div (continuous_const.sub (hf.mul hg)) (fun x => reciprocal_gap_in_disk (hn x ▸ h1) (hm x ▸ h1))
  unfold doubleDensity pairProduct
  apply Continuous.mul
  · apply continuous_finsetProd
    intro j _
    apply continuous_finsetProd
    intro i _
    let a : Fin n := ⟨i.val,i.isLt.trans j.isLt⟩
    exact (ph (v a) (v j) (hv a) (hv j) (hvn a) (hvn j)).mul (ph (w a) (w j) (hw a) (hw j) (hwn a) (hwn j))
  · apply continuous_finsetProd
    intro i _
    exact (((hv i).pow A).mul ((hw i).pow B)).div ((continuous_const.sub (tr _ (hv i) (hvn i))).sub (tr _ (hw i) (hwn i)))
      (fun x => real_double_gap hρ h1.le hE (hvn i x) (hwn i x))

theorem doubleCircle_as_torus {n : ℕ} (A B : ℕ) {E ρ : ℝ} (hρ : 0<ρ) (h1 : ρ<1) (hE : ρ+ρ⁻¹<E) :
    doubleCircleCoefficient n A B ρ E = (n.factorial:ℂ)⁻¹ *
      torusMean ρ (fun w : Fin n → ℂ => torusMean ρ (fun v : Fin n → ℂ => doubleDensity A B E v w)) := by
  let X := Fin n → ℝ
  let F := fun x : X × X => doubleDensity A B E (fun i => siteCirclePoint ρ (x.1 i)) (fun i => siteCirclePoint ρ (x.2 i))
  let T := angularCube n
  have hi : IntegrableOn F (T ×ˢ T) volume := (angular_double_continuous A B hρ h1 hE).continuousOn.integrableOn_compact ((cube_compact n).prod (cube_compact n))
  rw [Measure.volume_eq_prod,IntegrableOn,←Measure.prod_restrict] at hi
  have hf : (∫ z in T ×ˢ T,F z)=∫ y in T, ∫ x in T,F (x,y) := by
    rw [Measure.volume_eq_prod,←Measure.prod_restrict]
    exact integral_prod_symm F hi
  unfold doubleCircleCoefficient torusMean
  change ((n.factorial:ℂ)*(2*(Real.pi:ℂ))^(2*n))⁻¹*(∫ z in T ×ˢ T,F z)=_
  rw [hf,integral_const_mul,two_mul n,pow_add,mul_inv_rev,mul_inv_rev]
  dsimp only [F,T]
  ring

theorem doubleCircle_eq_physical_site {n : ℕ} (A B : ℕ) {E ρ : ℝ} (hρ : 0<ρ) (h1 : ρ<1) (hE : ρ+ρ⁻¹<E) :
    doubleCircleCoefficient n A B ρ E=siteCoefficient n A (B:ℤ) E := by
  rw [doubleCircle_as_torus A B hρ h1 hE,←siteOuter_unit]
  congr 1
  rw [torusMean_annular hρ h1.le n _ (fun w hw => siteOuterDensity_analytic hρ h1 hE hw)]
  exact torusMean_congr hρ.le (physical_double_residues A B hρ h1 hE)

theorem physical_site_real_interchange (n A B : ℕ) {E : ℝ} (hE : 2<E) :
    siteCoefficient n A (B:ℤ) E=siteCoefficient n B (A:ℤ) E := by
  obtain ⟨ρ,hρ,h1,hq⟩ := real_double_radius hE
  rw [←doubleCircle_eq_physical_site A B hρ h1 hq,←doubleCircle_eq_physical_site B A hρ h1 hq]
  exact doubleCircleCoefficient_swap _ _ _ _ _

end
end LinIsing.ISO
