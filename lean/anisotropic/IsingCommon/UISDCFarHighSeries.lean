import IsingCommon.UISDCEqualHolomorphicSeries
import IsingCommon.ISOSmallParticle
import IsingCommon.ISOOneParticle

/-! The original complex far-field estimates for the actual complete coefficients. -/
namespace LinIsing.UISDC.EqualRatio
noncomputable section
open Set Filter Asymptotics MeasureTheory Complex Targets
open scoped Topology BigOperators
set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false

theorem far_geometry {ζ : ℂ} (h : 8<‖ζ‖) : ζ≠0 ∧ ‖ζ⁻¹‖≤1/8 ∧ ISO.energy ζ=ISO.energy ζ⁻¹ := by
  have hp : 0<‖ζ‖:=by linarith
  refine ⟨norm_pos_iff.mp hp,?_,?_⟩
  · rw [norm_inv,←one_div];gcongr
  · simp [ISO.energy,add_comm]

theorem isotropic_root_far_bound {ζ : ℂ} (h : 8<‖ζ‖) (q:ℝ) :
    ‖ISO.angleRoot (ISO.energy ζ) q‖≤2/‖ζ‖ := by
  obtain ⟨hz,hr,he⟩:=far_geometry h
  rw [he]
  simpa only [norm_inv,div_eq_mul_inv] using ISO.small_physical_root (inv_ne_zero hz) hr q

theorem isotropic_root_far_half {ζ : ℂ} (h : 8<‖ζ‖) (q:ℝ) :
    ‖ISO.angleRoot (ISO.energy ζ) q‖≤1/2 :=
  (isotropic_root_far_bound h q).trans ((div_le_iff₀ (by linarith : 0<‖ζ‖)).mpr (by linarith))

theorem isotropic_coefficient_far_bound {ζ : ℂ} (h : 8<‖ζ‖) (N : ℕ) :
    ‖isoCoefficient N ζ‖≤(32/‖ζ‖)^(N^2)/(N.factorial:ℝ) := by
  obtain ⟨hz,hr,he⟩:=far_geometry h
  rcases eq_or_ne N 0 with rfl|hn
  · norm_num [isoCoefficient,Angular.signedIsotropicCoefficient,Angular.coefficient]
  rw [manuscript_coefficient hz (by linarith)]
  change ‖ISO.particleCoefficient .plus N (ISO.energy ζ)‖≤_
  rw [he]
  have H:=ISO.small_particle_bound N (Nat.pos_of_ne_zero hn) .plus (inv_ne_zero hz) hr
  rw [norm_inv,←div_eq_mul_inv,←pow_two] at H
  apply H.trans
  gcongr
  have hx : (3:ℝ)≤4^(N^2) := by
    have H : (4:ℝ)^1≤4^(N^2):=pow_le_pow_right₀ (by norm_num) (by nlinarith [Nat.pos_of_ne_zero hn])
    norm_num at H;linarith
  rw [show (32:ℝ)/‖ζ‖=4*(8/‖ζ‖) by ring,mul_pow]
  exact mul_le_mul_of_nonneg_right hx (by positivity)

theorem isotropic_complete_first {ζ : ℂ} (h : 1<‖ζ‖) :
    isoCoefficient 1 ζ=(ζ+ζ⁻¹-2)⁻¹ := by
  have hz:=norm_pos_iff.mp (zero_lt_one.trans h)
  rw [manuscript_coefficient hz h.ne']
  simpa [ISO.energy,ISO.signValue] using ISO.one_particle_exact (ISO.energy_mem_slit hz h.ne') .plus

theorem isotropic_coefficient_far_isBigO (N : ℕ) :
    (fun ζ : ℂ => isoCoefficient N ζ) =O[cocompact ℂ]
      (fun ζ : ℂ => (ζ⁻¹) ^ (N ^ 2)) := by
  apply IsBigO.of_bound ((32 : ℝ) ^ (N ^ 2) / (N.factorial : ℝ))
  filter_upwards [tendsto_norm_cocompact_atTop (eventually_gt_atTop (8 : ℝ))] with ζ hζ
  convert isotropic_coefficient_far_bound hζ N using 1
  rw [norm_pow, norm_inv, div_pow]
  ring

theorem isotropic_far_tail_term {ζ : ℂ} (hζ : 64 < ‖ζ‖)
    {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    ‖isoCoefficient (2 * n + m) ζ‖ ≤
      (32 / ‖ζ‖) ^ (m ^ 2) * (1 / 2 : ℝ) ^ n := by
  have hR : 0 < ‖ζ‖ := by linarith
  have hq : 0 ≤ 32 / ‖ζ‖ := by positivity
  have hqHalf : 32 / ‖ζ‖ ≤ (1 / 2 : ℝ) := (div_le_iff₀ hR).mpr (by linarith)
  have hexp : m ^ 2 + n ≤ (2 * n + m) ^ 2 := by nlinarith
  have hfact : (1 : ℝ) ≤ (2 * n + m).factorial := by
    exact_mod_cast (show 1 ≤ (2 * n + m).factorial from Nat.factorial_pos _)
  calc
    _ ≤ (32 / ‖ζ‖) ^ ((2 * n + m) ^ 2) / ((2 * n + m).factorial : ℝ) :=
      isotropic_coefficient_far_bound (by linarith) _
    _ ≤ (32 / ‖ζ‖) ^ ((2 * n + m) ^ 2) := div_le_self (by positivity) hfact
    _ ≤ (32 / ‖ζ‖) ^ (m ^ 2 + n) :=
      pow_le_pow_of_le_one hq (hqHalf.trans (by norm_num)) hexp
    _ = (32 / ‖ζ‖) ^ (m ^ 2) * (32 / ‖ζ‖) ^ n := pow_add _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq hqHalf n) (by positivity)

theorem isotropic_far_tail_summable {ζ : ℂ} (hζ : 64 < ‖ζ‖)
    {m : ℕ} (hm : 1 ≤ m) :
    Summable (fun n => ‖isoCoefficient (2 * n + m) ζ‖) :=
  (summable_geometric_two.mul_left ((32 / ‖ζ‖) ^ (m ^ 2))).of_nonneg_of_le
    (fun _ => norm_nonneg _) (isotropic_far_tail_term hζ hm)

theorem isotropic_far_tail_bound {ζ : ℂ} (hζ : 64 < ‖ζ‖)
    {m : ℕ} (hm : 1 ≤ m) :
    ‖∑' n : ℕ, isoCoefficient (2 * n + m) ζ‖ ≤
      2 * (32 / ‖ζ‖) ^ (m ^ 2) := by
  have hs := isotropic_far_tail_summable hζ hm
  apply (norm_tsum_le_tsum_norm hs).trans
  have hh := Summable.tsum_le_tsum (isotropic_far_tail_term hζ hm) hs
    (summable_geometric_two.mul_left ((32 / ‖ζ‖) ^ (m ^ 2)))
  rw [tsum_mul_left, tsum_geometric_two] at hh
  simpa only [mul_comm] using hh

theorem isotropic_high_fourth_root_bound {s : ℂ} (hs : ‖s‖ ≤ 1) :
    ‖(1 - s ^ 4) ^ (1 / 4 : ℂ)‖ ≤ 2 := by
  have hrad : ‖1 - s ^ 4‖ ≤ 2 := by
    have he := norm_sub_le (1 : ℂ) (s ^ 4)
    rw [norm_one, norm_pow] at he
    have hp := pow_le_one₀ (norm_nonneg s) hs (n := 4)
    linarith
  rw [show (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) by norm_num, Complex.norm_cpow_real]
  exact (Real.rpow_le_rpow (norm_nonneg _) hrad (by norm_num)).trans
    (Real.rpow_le_self_of_one_le (by norm_num : (1 : ℝ) ≤ 2) (by norm_num))

theorem isotropic_high_tail_identity {s : ℂ} (hs0 : s ≠ 0) (hs : ‖s‖ < 1 / 64) :
    isoReduced .high s - (1 - s ^ 4) ^ (1 / 4 : ℂ) / (1 - s) ^ 2 =
      ((1 - s ^ 4) ^ (1 / 4 : ℂ) / s) *
        ∑' n : ℕ, isoCoefficient (2 * n + 3) s⁻¹ := by
  have hspos : 0 < ‖s‖ := norm_pos_iff.mpr hs0
  have hfar : 64 < ‖s⁻¹‖ := by
    rw [norm_inv]
    rw [← one_div]
    apply (lt_div_iff₀ hspos).mpr
    nlinarith
  have hs1 : s ≠ 1 := by intro he; norm_num [he] at hs
  have hone : isoCoefficient 1 s⁻¹ = s / (1 - s) ^ 2 := by
    rw [isotropic_complete_first (by linarith : 1<‖s⁻¹‖),inv_inv]
    have hd : s⁻¹+s-2=(1-s)^2/s := by field_simp [hs0];ring
    rw [hd,inv_div]
  have hsum := (isotropic_far_tail_summable hfar (m := 1) (by omega)).of_norm
  rw [isoReduced,ite_eq_right hs0,hsum.tsum_eq_zero_add]
  simp only [Nat.mul_zero, zero_add, hone]
  have htail : (fun n : ℕ => isoCoefficient (2 * (n + 1) + 1) s⁻¹) =
      (fun n => isoCoefficient (2 * n + 3) s⁻¹) := by
    funext n
    congr 1
  rw [htail]
  field_simp
  ring

theorem isotropic_high_eighth_order_bound {s : ℂ} (hs : ‖s‖ < 1 / 64) :
    ‖isoReduced .high s -
      (1 - s ^ 4) ^ (1 / 4 : ℂ) / (1 - s) ^ 2‖ ≤
      (4 * (32 : ℝ) ^ 9) * ‖s‖ ^ 8 := by
  by_cases hs0 : s = 0
  · subst s
    simp [isoReduced,physical_high_origin]
  have hspos : 0 < ‖s‖ := norm_pos_iff.mpr hs0
  have hfar : 64 < ‖s⁻¹‖ := by
    rw [norm_inv]
    rw [← one_div]
    apply (lt_div_iff₀ hspos).mpr
    nlinarith
  have ht := isotropic_far_tail_bound hfar (m := 3) (by omega)
  rw [norm_inv, div_inv_eq_mul] at ht
  norm_num only [Nat.reducePow] at ht
  rw [isotropic_high_tail_identity hs0 hs, norm_mul, norm_div]
  calc
    _ ≤ (2 / ‖s‖) * (2 * (32 * ‖s‖) ^ 9) :=
      mul_le_mul (div_le_div_of_nonneg_right
        (isotropic_high_fourth_root_bound (by linarith)) (norm_nonneg s)) ht
        (norm_nonneg _) (by positivity)
    _ = _ := by field_simp; ring

theorem isotropic_high_eighth_order :
    (fun s : ℂ => isoReduced .high s -
      (1 - s ^ 4) ^ (1 / 4 : ℂ) / (1 - s) ^ 2) =O[𝓝 0] (fun s : ℂ => s ^ 8) := by
  apply IsBigO.of_bound (4 * (32 : ℝ) ^ 9)
  have he : ∀ᶠ s : ℂ in 𝓝 0, ‖s‖ < 1 / 64 :=
    (isOpen_lt continuous_norm continuous_const).mem_nhds (by norm_num)
  filter_upwards [he] with s hs
  simpa only [norm_pow] using isotropic_high_eighth_order_bound hs

end
end LinIsing.UISDC.EqualRatio
