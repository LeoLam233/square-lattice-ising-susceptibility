import IsingCommon.ISOPhysical
import IsingCommon.ISORawPair
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! At real temperature the published site integrand contains the cosine of
the total momentum. Reflection of all real angles converts it into the Fourier
coefficient (2), with exactly the same finite-volume-correlation input. -/
namespace LinIsing.ISO

noncomputable section
open MeasureTheory Set
open scoped BigOperators

def realDispersionRoot (W : ℝ) : ℝ := (W + Real.sqrt (W^2-1))⁻¹

theorem diskRoot_of_real_gt_one {W : ℝ} (hW : 1 < W) :
    diskRoot (W : ℂ) = (realDispersionRoot W : ℂ) := by
  let a := W + Real.sqrt (W^2-1)
  have ha : 1 < a := lt_of_lt_of_le hW (le_add_of_nonneg_right (Real.sqrt_nonneg _))
  have hsq : 0 ≤ W^2-1 := by nlinarith [sq_nonneg (W-1)]
  have he : a^2 - 2*W*a + 1 = 0 := by dsimp [a]; nlinarith [Real.sq_sqrt hsq]
  have hr : solvesDispersion (W : ℂ) (a : ℂ) := by
    unfold solvesDispersion
    exact_mod_cast he
  have hn : ‖((a : ℂ)⁻¹)‖ < 1 := by
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < a)]
    exact inv_lt_one_of_one_lt₀ ha
  have hw : offSegment (W : ℂ) := Or.inr (by simpa [abs_of_pos (by linarith : 0 < W)] using hW)
  simpa only [realDispersionRoot, Complex.ofReal_inv] using diskRoot_unique hw (dispersion_inverse hr) hn

theorem continuous_real_angleRoot {E : ℝ} (hE : 2 < E) :
    Continuous (fun q : ℝ => angleRoot (E : ℂ) q) := by
  have hW (q : ℝ) : 1 < E - Real.cos q := by linarith [Real.cos_le_one q]
  have hroot (q : ℝ) : angleRoot (E : ℂ) q = (realDispersionRoot (E-Real.cos q) : ℂ) := by
    unfold angleRoot
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sub, diskRoot_of_real_gt_one (hW q)]
  simp_rw [hroot]
  apply Complex.continuous_ofReal.comp
  apply Continuous.inv₀ (f := fun q : ℝ => E - Real.cos q + Real.sqrt ((E - Real.cos q)^2 - 1))
  · fun_prop
  · intro q
    linarith [hW q, Real.sqrt_nonneg ((E - Real.cos q)^2 - 1)]

theorem pairSquared_reciprocal_angles (u v : ℂ) {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) :
    pairSquared u v z⁻¹ w⁻¹ = pairSquared u v z w := by
  unfold pairSquared
  by_cases h : 1-u*v = 0
  · simp [h]
  · field_simp [hz, hw, h]
    ring

def siteBase {N : ℕ} (A : ℕ) (E : ℂ) (q : Fin N → ℝ) : ℂ :=
  actualPairs (fun i => angleRoot E (q i)) (fun i => (q i : ℂ)) *
    ∏ i, (angleRoot E (q i))^A * oneBody (angleRoot E (q i))

theorem siteBase_neg {N : ℕ} (A : ℕ) (E : ℂ) (q : Fin N → ℝ) :
    siteBase A E (-q) = siteBase A E q := by
  have hu (i : Fin N) : angleRoot E ((-q) i) = angleRoot E (q i) := by simp [angleRoot]
  have hz (i : Fin N) : anglePoint ((-q) i) = (anglePoint (q i))⁻¹ := by
    simp [anglePoint, neg_mul, Complex.exp_neg]
  unfold siteBase actualPairs
  simp_rw [hu, hz]
  have hp (i j : Fin N) : pairSquared (angleRoot E (q i)) (angleRoot E (q j))
      (anglePoint (q i))⁻¹ (anglePoint (q j))⁻¹ =
      pairSquared (angleRoot E (q i)) (angleRoot E (q j)) (anglePoint (q i)) (anglePoint (q j)) :=
    pairSquared_reciprocal_angles _ _ (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)
  simp_rw [hp]

def fourierAngle {N : ℕ} (B : ℤ) (q : Fin N → ℝ) : ℝ := (B : ℝ) * ∑ i, q i

theorem angle_power_product {N : ℕ} (B : ℤ) (q : Fin N → ℝ) :
    (∏ i, anglePoint (q i)^B) = anglePoint (fourierAngle B q) := by
  unfold anglePoint fourierAngle
  simp_rw [← Complex.exp_int_mul]
  rw [← Complex.exp_sum]
  congr 1
  push_cast
  rw [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem cube_compact (N : ℕ) : IsCompact (angularCube N) :=
  isCompact_univ_pi fun _ => isCompact_Icc

theorem neg_mem_angularCube {N : ℕ} (q : Fin N → ℝ) :
    (-q) ∈ angularCube N ↔ q ∈ angularCube N := by
  simp only [angularCube, mem_univ_pi, Pi.neg_apply, mem_Icc]
  constructor <;> intro h i <;> obtain ⟨h₁, h₂⟩ := h i <;> constructor <;> linarith

theorem angular_integral_neg {N : ℕ} (f : (Fin N → ℝ) → ℂ) :
    (∫ q in angularCube N, f (-q)) = ∫ q in angularCube N, f q := by
  have hmeas := (cube_compact N).measurableSet
  rw [← integral_indicator hmeas, ← integral_indicator hmeas]
  have he : (angularCube N).indicator (fun q => f (-q)) =
      fun q => (angularCube N).indicator f (-q) := by
    funext q
    by_cases hq : q ∈ angularCube N <;> simp [Set.indicator, hq, neg_mem_angularCube]
  rw [he]
  have hreal : MeasurePreserving (fun t : ℝ => -t) := by
    refine ⟨measurable_neg, ?_⟩
    simpa using Real.map_volume_mul_left (a := -1) (by norm_num)
  have hp : MeasurePreserving (fun q : Fin N → ℝ => -q) :=
    volume_preserving_pi (fun _ => hreal)
  have : (volume : Measure (Fin N → ℝ)).IsNegInvariant := ⟨hp.map_eq⟩
  exact integral_neg_eq_self _ _

theorem siteCoefficient_as_fourier {N : ℕ} (A : ℕ) (B : ℤ) (E : ℂ) :
    siteCoefficient N A B E =
      ((N.factorial : ℂ)*(2*(Real.pi : ℂ))^N)⁻¹ *
      ∫ q in angularCube N, siteBase A E q * anglePoint (fourierAngle B q) := by
  unfold siteCoefficient
  congr 1
  apply setIntegral_congr_fun (cube_compact N).measurableSet
  intro q _
  dsimp only
  rw [← angle_power_product]
  unfold siteBase
  simp only [Finset.prod_mul_distrib]
  ring

theorem cosineSite_as_mode {N : ℕ} (A : ℕ) (B : ℤ) (E : ℂ) :
    cosineSite N A B E =
      ((N.factorial : ℂ)*(2*(Real.pi : ℂ))^N)⁻¹ *
      ∫ q in angularCube N, siteBase A E q * (Real.cos (fourierAngle B q) : ℂ) := by
  unfold cosineSite
  congr 1
  apply setIntegral_congr_fun (cube_compact N).measurableSet
  intro q _
  unfold siteBase fourierAngle
  ring

theorem siteBase_continuous {N : ℕ} (A : ℕ) {E : ℝ} (hE : 2 < E) :
    Continuous (siteBase (N := N) A (E : ℂ)) := by
  have hslit : (E : ℂ).im ≠ 0 ∨ 2 < |(E : ℂ).re| := Or.inr (by simpa [abs_of_pos (by linarith : 0 < E)] using hE)
  have hu (q : Fin N → ℝ) (i : Fin N) : ‖angleRoot (E : ℂ) (q i)‖ < 1 := by
    unfold angleRoot
    rw [← Complex.ofReal_cos]
    exact (diskRoot_spec (energy_angle_offSegment hslit (q i))).2
  have hroot (i : Fin N) : Continuous (fun q : Fin N → ℝ => angleRoot (E : ℂ) (q i)) :=
    (continuous_real_angleRoot hE).comp (continuous_apply i)
  have hangle (i : Fin N) : Continuous (fun q : Fin N → ℝ => anglePoint (q i)) := by unfold anglePoint; fun_prop
  unfold siteBase actualPairs pairProduct
  apply Continuous.mul
  · apply continuous_finsetProd
    intro j _
    apply continuous_finsetProd
    intro i _
    let a : Fin N := ⟨i.val, i.isLt.trans j.isLt⟩
    unfold pairSquared
    have hnum := ((hroot a).mul (hroot j)).neg.div ((hangle a).mul (hangle j))
      (fun _ => mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _))
    have hquot := ((hangle a).sub (hangle j)).div (continuous_const.sub ((hroot a).mul (hroot j)))
      (fun q => reciprocal_gap_in_disk (hu q a) (hu q j))
    exact hnum.mul (hquot.pow 2)
  · apply continuous_finsetProd
    intro i _
    apply (hroot i).pow A |>.mul
    unfold oneBody
    exact (continuous_const.mul (hroot i)).div (continuous_const.sub ((hroot i).pow 2))
      (fun q => by rw [pow_two]; exact reciprocal_gap_in_disk (hu q i) (hu q i))

theorem cosineSite_eq_siteCoefficient {N : ℕ} (A : ℕ) (B : ℤ) {E : ℝ} (hE : 2 < E) :
    cosineSite N A B (E : ℂ) = siteCoefficient N A B (E : ℂ) := by
  let f := fun q : Fin N → ℝ => siteBase A (E : ℂ) q * anglePoint (fourierAngle B q)
  have hf : Continuous f := by
    apply (siteBase_continuous A hE).mul
    unfold anglePoint fourierAngle
    fun_prop
  have hr : (∫ q in angularCube N, f (-q)) = ∫ q in angularCube N, f q := angular_integral_neg f
  have hsum (q : Fin N → ℝ) :
      f q + f (-q) = 2 * (siteBase A (E : ℂ) q * (Real.cos (fourierAngle B q) : ℂ)) := by
    have hneg : fourierAngle B (-q) = -fourierAngle B q := by simp [fourierAngle, Finset.sum_neg_distrib]
    have hpoint : anglePoint (-(fourierAngle B q : ℂ)) = (anglePoint (fourierAngle B q))⁻¹ := by
      unfold anglePoint; rw [neg_mul, Complex.exp_neg]
    dsimp only [f]
    rw [siteBase_neg, hneg, Complex.ofReal_neg, hpoint, ← mul_add, anglePoint_trace, ← Complex.ofReal_cos]
    ring
  have hi : IntegrableOn f (angularCube N) volume := hf.continuousOn.integrableOn_compact (cube_compact N)
  have hi' : IntegrableOn (fun q => f (-q)) (angularCube N) volume :=
    (hf.comp continuous_neg).continuousOn.integrableOn_compact (cube_compact N)
  have he : 2 * (∫ q in angularCube N, siteBase A (E : ℂ) q * (Real.cos (fourierAngle B q) : ℂ)) =
      2 * (∫ q in angularCube N, f q) := by
    rw [← integral_const_mul]
    simp_rw [← hsum]
    rw [integral_add hi hi', hr, two_mul]
  rw [cosineSite_as_mode, siteCoefficient_as_fourier]
  exact congrArg _ (mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) he)

theorem energy_real_gt_two {p : Phase} {s : ℝ} (hs : s ∈ realInterval p) :
    2 < s + s⁻¹ := by
  have hpos : 0 < s := by
    cases p with
    | high => exact hs.1
    | low => exact lt_trans zero_lt_one hs
  have hne : s ≠ 1 := by
    cases p with
    | high => exact hs.2.ne
    | low => exact (show 1 < s from hs).ne'
  calc
    2 < (s*s+1)/s := (lt_div_iff₀ hpos).mpr (by nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hne)])
    _ = s + s⁻¹ := by field_simp

/-- The real plus-state (or unique-state) connected finite-box limit is now
identified with the actual complex Fourier coefficient at every lattice site. -/
theorem physical_fourier_site_input (hpub : PublishedSiteExpansion) (p : Phase) (s : ℝ)
    (hs : s ∈ realInterval p) (z : Site) :
    HasSum (fun m : ℕ => prefactor p (s : ℂ) *
      siteCoefficient (particleNumber p m) z.1.natAbs z.2 (energy (s : ℂ)))
      ((realConnected p s z : ℝ) : ℂ) := by
  have hcos := physical_cosine_site_input hpub p s hs z
  have hE : energy (s : ℂ) = ((s + s⁻¹ : ℝ) : ℂ) := by simp [energy]
  rw [hE] at hcos ⊢
  simpa only [cosineSite_eq_siteCoefficient _ _ (energy_real_gt_two hs)] using hcos

end
end LinIsing.ISO
