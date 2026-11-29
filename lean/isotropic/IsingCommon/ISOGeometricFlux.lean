import IsingCommon.ISOFourierEvaluation
import IsingCommon.ISOSlitRoot
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecificLimits.Normed

/-! ISO 206–215. The lattice sum in the first coordinate gives the
rational factor of the physical constrained integral. Compact angular
fibers provide an integrable geometric majorant for the exchange. -/
namespace LinIsing.ISO

noncomputable section
open MeasureTheory Filter Set
open scoped Topology BigOperators

theorem two_sided_geometric {z : ℂ} (hz : ‖z‖<1) :
    HasSum (fun a : ℤ => z^a.natAbs) ((1+z)/(1-z)) := by
  have h := hasSum_geometric_of_norm_lt_one hz
  have hpos : HasSum (fun n : ℕ => z^(n:ℤ).natAbs) (1-z)⁻¹ := by simpa using h
  have hneg : HasSum (fun n : ℕ => z^(-(n+1:ℤ)).natAbs) ((1-z)⁻¹*z) := by
    simpa only [Int.natAbs_neg,←Nat.cast_succ,Int.natAbs_natCast,pow_succ] using h.mul_right z
  have hr := HasSum.of_nat_of_neg_add_one (f:=fun a : ℤ => z^a.natAbs) hpos hneg
  convert hr using 1
  rw [div_eq_mul_inv]
  ring

theorem two_sided_geometric_summable {ρ : ℝ} (hρ : 0≤ρ) (h1 : ρ<1) :
    Summable (fun a : ℤ => ρ^a.natAbs) := by
  have hg := summable_geometric_of_lt_one hρ h1
  apply Summable.of_nat_of_neg_add_one
  · simpa using hg
  · simpa only [Int.natAbs_neg,←Nat.cast_succ,Int.natAbs_natCast,pow_succ] using hg.mul_right ρ

theorem sign_zpow_abs (σ : Sign) (a : ℤ) : (signValue σ)^a=(signValue σ)^a.natAbs := by
  cases a with
  | ofNat n => simp
  | negSucc n =>
    have hs : (signValue σ)⁻¹=signValue σ := by cases σ <;> norm_num [signValue]
    change (signValue σ)^(-(↑(n+1):ℤ))=(signValue σ)^(n+1)
    rw [zpow_neg,←inv_zpow,hs,zpow_natCast]

theorem geometric_integral_compact {m : ℕ} (Z H : (Fin m → ℝ) → ℂ)
    (hZ : Continuous Z) (hH : Continuous H) (hz : ∀ x ∈ angularCube m, ‖Z x‖<1) :
    HasSum (fun a : ℤ => ∫ x in angularCube m, Z x^a.natAbs*H x)
      (∫ x in angularCube m, (1+Z x)/(1-Z x)*H x) := by
  have hne : (angularCube m).Nonempty := ⟨0,mem_univ_pi.mpr (fun _ => by simp [Real.pi_pos.le])⟩
  obtain ⟨w,hw,hmax⟩ := (cube_compact m).exists_isMaxOn hne hZ.norm.continuousOn
  obtain ⟨B,hB⟩ := (cube_compact m).bddAbove_image hH.norm.continuousOn
  let ρ := ‖Z w‖
  have hρ : 0≤ρ := norm_nonneg _
  have hρ1 : ρ<1 := hz w hw
  have hρsum := two_sided_geometric_summable hρ hρ1
  apply hasSum_integral_of_dominated_convergence (fun a : ℤ => fun _ => ρ^a.natAbs*B)
  · intro a
    exact ((hZ.pow a.natAbs).mul hH).aestronglyMeasurable
  · intro a
    filter_upwards [ae_restrict_mem (μ:=volume) (cube_compact m).measurableSet] with x hx
    rw [norm_mul,norm_pow]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hmax hx) _) (hB (mem_image_of_mem _ hx)) (norm_nonneg _) (pow_nonneg hρ _)
  · exact Eventually.of_forall fun _ => hρsum.mul_right B
  · exact integrableOn_const (cube_compact m).measure_ne_top
  · filter_upwards [ae_restrict_mem (μ:=volume) (cube_compact m).measurableSet] with x hx
    exact (two_sided_geometric (hz x hx)).mul_right _

theorem siteBase_powers {n : ℕ} (A : ℕ) (E : ℂ) (q : Fin n → ℝ) :
    siteBase A E q=(∏ i,angleRoot E (q i))^A * siteBase 0 E q := by
  simp [siteBase,Finset.prod_mul_distrib,Finset.prod_pow,mul_left_comm]

theorem coordinates_product_inside {m : ℕ} {E : ℂ} (hE : E.im≠0 ∨ 2 < |E.re|) (q : Fin (m+1) → ℝ) :
    ‖∏ i,angleRoot E (q i)‖<1 := by
  have hn (i : Fin (m+1)) : ‖angleRoot E (q i)‖<1 := by
    unfold angleRoot
    rw [←Complex.ofReal_cos]
    exact (diskRoot_spec (energy_angle_offSegment hE (q i))).2
  rw [norm_prod,Fin.prod_univ_castSucc]
  have h := Finset.prod_le_one₀ (s:=Finset.univ (α:=Fin m)) (fun i _ => norm_nonneg (angleRoot E (q i.castSucc))) (fun i _ => (hn i.castSucc).le)
  exact (mul_le_mul_of_nonneg_right h (norm_nonneg _)).trans_lt (by simpa using hn (Fin.last m))

theorem physical_site_sum_first_coordinate {m : ℕ} {E : ℂ} (hE : E.im≠0 ∨ 2 < |E.re|) (σ : Sign) :
    HasSum (fun a : ℤ => signValue σ^a * siteMarginal m a.natAbs E (signAngle σ))
      (particleCoefficient σ (m+1) E) := by
  let q := fun x : Fin m → ℝ => constrainedAngles σ x
  let Z := fun x => signValue σ*∏ i,angleRoot E (q x i)
  let H := fun x => siteBase 0 E (q x)
  have hq : Continuous q := (totalAngleSection_continuous m).comp (continuous_const.prodMk continuous_id)
  have hr : Continuous (fun r : ℝ => angleRoot E r) := continuous_iff_continuousAt.mpr fun r =>
    (physical_root_angle_analytic hE r).continuousAt.comp Complex.continuous_ofReal.continuousAt
  have hZ : Continuous Z := continuous_const.mul (continuous_finsetProd _ (fun i _ => hr.comp ((continuous_apply i).comp hq)))
  have hH : Continuous H := (siteBase_continuous_slit 0 hE).comp hq
  have hs : ‖signValue σ‖=1 := by cases σ <;> simp [signValue]
  have hgap (x : Fin m → ℝ) : ‖Z x‖ < 1 := by simpa [Z,norm_mul,hs] using coordinates_product_inside hE (q x)
  have hh := (geometric_integral_compact Z H hZ hH (fun x _ => hgap x)).mul_left (haarFactor (m+1))
  have hterm (a : ℤ) : (haarFactor (m+1))*(∫ x in angularCube m, Z x^a.natAbs * H x) =
      signValue σ^a*siteMarginal m a.natAbs E (signAngle σ) := by
    have hp (x : Fin m → ℝ) : Z x^a.natAbs*H x=signValue σ^a*siteBase a.natAbs E (q x) := by
      rw [siteBase_powers a.natAbs E (q x),sign_zpow_abs]
      simp [Z,H,mul_pow,mul_assoc]
    simp_rw [hp,integral_const_mul]
    change _ = signValue σ^a*(haarFactor (m+1)*(∫ x in angularCube m,siteBase a.natAbs E (q x)))
    ring
  have hval (x : Fin m → ℝ) : (1+Z x)/(1-Z x)*H x =
      bulkDensity σ (fun i => angleRoot E (q x i)) (fun i => (q x i:ℂ)) := by
    simp [Z,H,siteBase,bulkDensity,mul_assoc]
  simp_rw [hterm,hval] at hh
  exact hh

end
end LinIsing.ISO
