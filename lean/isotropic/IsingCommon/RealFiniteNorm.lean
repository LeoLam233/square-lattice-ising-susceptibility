import IsingCommon.RealDetProduct

/-! The fourth-root normalization of the finite cylinder. The prefactor
is precisely the prescribed physical phase convention. -/
namespace LinIsing.UISDC.RealSpin.Curve
noncomputable section
open Spin External RealPlane
open scoped BigOperators
variable {m n : ℕ} [NeZero m] [NeZero n] {q : Phase} {x y : ℝ}

theorem prefix_pos (h : realPhase q x y) : 0 < realPrefix q (realP x y) := by
  cases q
  · have b : 0 < realP x y ∧ realP x y < 1 := h.2.2
    rw [realPrefix]
    exact mul_pos (Real.rpow_pos_of_pos (by nlinarith [b.1,b.2] : 0 < 1-realP x y^2) _)
      (Real.rpow_pos_of_pos b.1 _)
  · have b : 1 < realP x y := h.2.2
    have t := inv_lt_one_of_one_lt₀ b
    have a : 0 < (realP x y)⁻¹ := inv_pos.mpr (by linarith)
    exact Real.rpow_pos_of_pos (by nlinarith : 0 < 1-((realP x y)⁻¹)^2) _

theorem prefix_fourth (h : realPhase q x y) :
    realPrefix q (realP x y) ^ 4 = |1-((realP x y)⁻¹)^2| := by
  cases q
  · have b : 0 < realP x y ∧ realP x y < 1 := h.2.2
    have t : 1 < (realP x y)⁻¹ := one_lt_inv₀ b.1 |>.mpr b.2
    have a : 0 ≤ 1-realP x y^2 := by nlinarith [b.1,b.2]
    rw [realPrefix,mul_pow,←Real.rpow_mul_natCast a,←Real.rpow_mul_natCast b.1.le,
      abs_of_neg (by nlinarith : 1-((realP x y)⁻¹)^2 < 0)]
    norm_num
    have e := b.1
    field_simp
  · have b : 1 < realP x y := h.2.2
    have t := inv_lt_one_of_one_lt₀ b
    have a : 0 < (realP x y)⁻¹ := inv_pos.mpr (by linarith)
    have d : 0 ≤ 1-((realP x y)⁻¹)^2 := by nlinarith
    rw [realPrefix,←Real.rpow_mul_natCast d,abs_of_nonneg d]
    norm_num

theorem endpoints_prefix (h : realPhase q x y) :
    |endpoints x y| = realPrefix q (realP x y) ^ 4 * gap x y ^ 2 := by
  have a : 2 * B x * ell y = (realP x y)⁻¹ * gap x y := by
    rw [realP,gap_eq h.1,B,D]
    have d := D_pos h.2.1
    unfold D at d
    field_simp
  have k : top x y - bottom x y = 2 * B x * ell y := by rw [top,bottom,ell];ring
  have e : endpoints x y = (1-((realP x y)⁻¹)^2)*gap x y^2 := by
    calc
      _ = gap x y ^ 2 - (top x y - bottom x y)^2 := by rw [endpoints,gap];ring
      _ = _ := by rw [k,a];ring
  rw [e,abs_mul,abs_of_nonneg (sq_nonneg (gap x y)),prefix_fourth h]

def corr {n : ℕ} (p a : Fin n → ℝ) :=
  Real.sqrt (Real.sqrt (Cauchy.crossRev p a ^ 2 /
    (|Cauchy.crossRev p p| * Cauchy.crossRev a a)))

omit [NeZero n] in
theorem corr_fourth {p a : Fin n → ℝ} (ha : 0 ≤ Cauchy.crossRev a a) :
    corr p a ^ 4 = Cauchy.crossRev p a ^ 2 / (|Cauchy.crossRev p p| * Cauchy.crossRev a a) := by
  rw [corr,show 4=2*2 from rfl,pow_mul,Real.sq_sqrt (Real.sqrt_nonneg _),
    Real.sq_sqrt (by positivity)]

namespace Fan
variable (u : Fan m n)

theorem PP_ne (h : realPhase q x y) : u.PP x y ≠ 0 := by
  intro t
  have e := u.fourth_ratio h
  rw [t,mul_zero,zero_mul,zero_pow (by decide),mul_zero] at e
  exact (pow_ne_zero 4 (u.PQ_pos h).ne') e.symm

theorem normalized_det (h : realPhase q x y) :
    |(u.dMat x y).det| = realPrefix q (realP x y) * corr (u.rp x y) (u.ra x y) := by
  have a : 0 ≤ Cauchy.crossRev (u.ra x y) (u.ra x y) := by
    rw [u.AA_prod]
    positivity
  have p := prefix_pos h
  have v := gap_pos h
  have z := u.QQ_pos h
  have t := u.PP_ne h
  have d : 0 ≤ corr (u.rp x y) (u.ra x y) := Real.sqrt_nonneg _
  apply (pow_left_inj₀ (abs_nonneg _) (mul_nonneg p.le d) (show 4≠0 by decide)).mp
  rw [mul_pow (realPrefix _ _),corr_fourth a,u.PA_prod,u.PP_prod h,u.AA_prod,
    abs_mul,abs_mul,endpoints_prefix h,abs_of_nonneg (sq_nonneg (gap x y)),
    abs_of_nonneg (show 0 ≤ u.PP x y ^ 4 by positivity)]
  field_simp
  simpa only [mul_pow,pow_mul,mul_assoc] using u.fourth_ratio h

end Fan

theorem cylinder_spectrum (h : realPhase q x y) (w a : ℕ) (b : ℤ) :
    (cylinderPair x y (a,b) w:ℂ) = ∑ t ∈ lists (len w), if Even t.length then
      signedWave x y w a (b:Side w).val t * ((realPrefix q (realP x y) *
        corr ((evenFan w).rp x y) ((evenFan w).ra x y) *
        FormFactor.weight ((evenFan w).W x y) ((evenFan w).points x y) t:ℝ):ℂ) else 0 := by
  rw [signed_spectrum h w a b ((evenFan w).nonsingular h),(evenFan w).normalized_det h]

end
end LinIsing.UISDC.RealSpin.Curve
