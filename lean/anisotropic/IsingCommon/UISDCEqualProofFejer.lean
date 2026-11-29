import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Order.Round
import Mathlib.Tactic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.PSeries

/-! UISDC 1525–1557. Finite triangular windows, the entire complex Fejér kernel, localization by the true period distance after Gaussian absorption and inverse-square packing. Pin-specific declaration provenance is recorded in workers/A2/reuse-declarations.tsv. -/


/- BoundaryJets.Tails.FejerKernel -/
namespace LinIsing.UISDC.EqualRatio.Fourier
noncomputable section
open scoped BigOperators

/-- The triangular Fourier kernel as a convolution of two length-L
blocks. Each difference b=i-j occurs L-|b| times. -/
def fejerKernel (L : ℕ) (z : ℂ) : ℂ :=
  (∑ i ∈ Finset.range L, ∑ j ∈ Finset.range L,
    Complex.exp (((i : ℂ) - (j : ℂ)) * Complex.I * z)) / (L : ℂ)

theorem exp_difference_geometric (i j : ℕ) (z : ℂ) :
    Complex.exp (((i : ℂ) - (j : ℂ)) * Complex.I * z) =
      Complex.exp (Complex.I * z) ^ i * Complex.exp (-Complex.I * z) ^ j := by
  rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1
  ring

theorem fejerKernel_geometric (L : ℕ) (z : ℂ) :
    fejerKernel L z =
      (∑ i ∈ Finset.range L, Complex.exp (Complex.I * z) ^ i) *
      (∑ j ∈ Finset.range L, Complex.exp (-Complex.I * z) ^ j) / (L : ℂ) := by
  unfold fejerKernel
  simp_rw [exp_difference_geometric, ← Finset.mul_sum, ← Finset.sum_mul]

theorem fejerKernel_entire (L : ℕ) : AnalyticOnNhd ℂ (fejerKernel L) Set.univ := by
  intro z _
  unfold fejerKernel
  apply AnalyticAt.div_const
  apply Finset.analyticAt_fun_sum
  intro i _
  apply Finset.analyticAt_fun_sum
  intro j _
  exact (analyticAt_const.mul analyticAt_id).cexp

theorem fejerKernel_norm_finite {L : ℕ} (hL : 0 < L) (z : ℂ) :
    ‖fejerKernel L z‖ ≤ (L : ℝ) * Real.exp ((L : ℝ) * |z.im|) := by
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  have he (i j : ℕ) (hi : i ∈ Finset.range L) (hj : j ∈ Finset.range L) :
      ‖Complex.exp (((i : ℂ) - (j : ℂ)) * Complex.I * z)‖ ≤
        Real.exp ((L : ℝ) * |z.im|) := by
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    have hi' : (i : ℝ) < L := by exact_mod_cast Finset.mem_range.mp hi
    have hj' : (j : ℝ) < L := by exact_mod_cast Finset.mem_range.mp hj
    have hid : |(i : ℝ) - (j : ℝ)| ≤ L := abs_le.mpr
      ⟨by linarith [Nat.cast_nonneg (α := ℝ) i],
       by linarith [Nat.cast_nonneg (α := ℝ) j]⟩
    have h := mul_le_mul_of_nonneg_right hid (abs_nonneg z.im)
    have hn : -(((i : ℝ) - (j : ℝ)) * z.im) ≤
        |(i : ℝ) - (j : ℝ)| * |z.im| := by
      rw [← abs_mul]
      exact neg_le_abs _
    simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
      Complex.natCast_re, Complex.natCast_im, Complex.I_re, Complex.I_im,
      zero_sub, sub_zero, mul_zero, zero_mul, mul_one, add_zero]
    exact hn.trans h
  unfold fejerKernel
  rw [norm_div, norm_natCast]
  apply (div_le_iff₀ hLr).mpr
  calc
    ‖∑ i ∈ Finset.range L, ∑ j ∈ Finset.range L,
      Complex.exp (((i : ℂ) - (j : ℂ)) * Complex.I * z)‖ ≤
        ∑ i ∈ Finset.range L, ∑ j ∈ Finset.range L,
          ‖Complex.exp (((i : ℂ) - (j : ℂ)) * Complex.I * z)‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum (fun _ _ => norm_sum_le _ _))
    _ ≤ ∑ _i ∈ Finset.range L, ∑ _j ∈ Finset.range L,
        Real.exp ((L : ℝ) * |z.im|) :=
      Finset.sum_le_sum (fun i hi => Finset.sum_le_sum (fun j hj => he i j hi hj))
    _ = _ := by simp; ring

theorem complex_sin_norm_le_exp_abs_im (z : ℂ) :
    ‖Complex.sin z‖ ≤ Real.exp |z.im| := by
  have h : ‖(2 : ℂ) * Complex.sin z‖ ≤
      ‖Complex.exp (-z * Complex.I)‖ + ‖Complex.exp (z * Complex.I)‖ := by
    rw [Complex.two_sin, norm_mul, Complex.norm_I, mul_one]
    exact norm_sub_le _ _
  rw [norm_mul, Complex.norm_ofNat, Complex.norm_exp, Complex.norm_exp] at h
  have h₁ : (-z * Complex.I).re = z.im := by simp
  have h₂ : (z * Complex.I).re = -z.im := by simp
  rw [h₁, h₂] at h
  have hp := Real.exp_le_exp.mpr (le_abs_self z.im)
  have hn := Real.exp_le_exp.mpr (neg_le_abs z.im)
  linarith

theorem real_sin_re_le_complex_sin_norm (z : ℂ) :
    |Real.sin z.re| ≤ ‖Complex.sin z‖ := by
  have hre : (Complex.sin z).re = Real.sin z.re * Real.cosh z.im := by
    rw [Complex.sin_eq]
    simp [← Complex.ofReal_sin, ← Complex.ofReal_cos,
      ← Complex.ofReal_cosh, ← Complex.ofReal_sinh]
  calc
    |Real.sin z.re| ≤ |Real.sin z.re| * Real.cosh z.im :=
      le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_cosh _)
    _ = |(Complex.sin z).re| := by
      rw [hre, abs_mul, abs_of_nonneg (Real.cosh_pos _).le]
    _ ≤ ‖Complex.sin z‖ := Complex.abs_re_le_norm _

theorem exponential_pair_sine (z : ℂ) :
    (1 - Complex.exp (Complex.I * z)) * (1 - Complex.exp (-Complex.I * z)) =
      4 * Complex.sin (z / 2) ^ 2 := by
  have hprod : Complex.exp (Complex.I * z) * Complex.exp (-Complex.I * z) = 1 := by
    rw [← Complex.exp_add]
    convert Complex.exp_zero using 1
    ring
  have hsum : Complex.exp (Complex.I * z) + Complex.exp (-Complex.I * z) =
      2 * Complex.cos z := by
    rw [Complex.two_cos]
    congr 1 <;> ring
  have hc := Complex.cos_two_mul_eq_one_sub (z / 2)
  rw [show 2 * (z / 2) = z by ring] at hc
  linear_combination hprod - hsum - 2 * hc

theorem fejerKernel_sine {L : ℕ} (hL : 0 < L) {z : ℂ}
    (hz : Complex.sin (z / 2) ≠ 0) :
    fejerKernel L z = Complex.sin ((L : ℂ) * z / 2) ^ 2 /
      ((L : ℂ) * Complex.sin (z / 2) ^ 2) := by
  have hLc : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  let Spos := ∑ i ∈ Finset.range L, Complex.exp (Complex.I * z) ^ i
  let Sneg := ∑ i ∈ Finset.range L, Complex.exp (-Complex.I * z) ^ i
  have hp := geom_sum_mul_neg (Complex.exp (Complex.I * z)) L
  have hm := geom_sum_mul_neg (Complex.exp (-Complex.I * z)) L
  have h : Spos * Sneg *
      ((1 - Complex.exp (Complex.I * z)) * (1 - Complex.exp (-Complex.I * z))) =
      (1 - Complex.exp (Complex.I * z) ^ L) * (1 - Complex.exp (-Complex.I * z) ^ L) := by
    calc
      _ = (Spos * (1 - Complex.exp (Complex.I * z))) *
          (Sneg * (1 - Complex.exp (-Complex.I * z))) := by ring
      _ = _ := by rw [hp, hm]
  have hpL : Complex.exp (Complex.I * z) ^ L = Complex.exp (Complex.I * ((L : ℂ) * z)) := by
    rw [← Complex.exp_nat_mul]
    congr 1
    ring
  have hmL : Complex.exp (-Complex.I * z) ^ L = Complex.exp (-Complex.I * ((L : ℂ) * z)) := by
    rw [← Complex.exp_nat_mul]
    congr 1
    ring
  rw [hpL, hmL, exponential_pair_sine, exponential_pair_sine] at h
  rw [fejerKernel_geometric]
  change Spos * Sneg / (L : ℂ) = _
  apply (div_eq_div_iff hLc (mul_ne_zero hLc (pow_ne_zero _ hz))).mpr
  linear_combination (L : ℂ) / 4 * h

theorem fejerKernel_norm_sine {L : ℕ} (hL : 0 < L) {z : ℂ}
    (hz : Real.sin (z.re / 2) ≠ 0) :
    ‖fejerKernel L z‖ ≤ Real.exp ((L : ℝ) * |z.im|) /
      ((L : ℝ) * |Real.sin (z.re / 2)| ^ 2) := by
  have hsin : Complex.sin (z / 2) ≠ 0 := by
    intro he
    have h := real_sin_re_le_complex_sin_norm (z / 2)
    simp only [Complex.div_ofNat_re, he, norm_zero] at h
    exact hz (abs_eq_zero.mp (le_antisymm h (abs_nonneg _)))
  rw [fejerKernel_sine hL hsin, norm_div, norm_mul, norm_pow, norm_pow, norm_natCast]
  have hbase : 0 < (L : ℝ) * |Real.sin (z.re / 2)| ^ 2 := by
    exact mul_pos (by exact_mod_cast hL) (sq_pos_of_ne_zero (abs_ne_zero.mpr hz))
  apply div_le_div₀ (Real.exp_pos _).le ?_ hbase
    (mul_le_mul_of_nonneg_left
      ((sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mpr (by
        simpa only [Complex.div_ofNat_re] using real_sin_re_le_complex_sin_norm (z / 2)))
      (Nat.cast_nonneg L))
  have h := pow_le_pow_left₀ (norm_nonneg _) (complex_sin_norm_le_exp_abs_im ((L : ℂ) * z / 2)) 2
  apply h.trans_eq
  rw [← Real.exp_nat_mul]
  congr 1
  simp only [Complex.div_ofNat_im, Complex.mul_im, Complex.natCast_re, Complex.natCast_im,
    zero_mul, add_zero, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) L)]
  ring

/-- Distance to the lattice of periods. The minimizing integer is
explicit, and the next theorem proves that it is a genuine minimum. -/
def periodDistance (x : ℝ) : ℝ :=
  |x - (round (x / (2 * Real.pi)) : ℝ) * (2 * Real.pi)|

theorem periodDistance_nonneg (x : ℝ) : 0 ≤ periodDistance x := abs_nonneg _

theorem periodDistance_minimal (x : ℝ) (k : ℤ) :
    periodDistance x ≤ |x - (k : ℝ) * (2 * Real.pi)| := by
  have hπ : 0 < 2 * Real.pi := by positivity
  have h := mul_le_mul_of_nonneg_right
    (round_le (x / (2 * Real.pi)) k) hπ.le
  have he (j : ℤ) : |x / (2 * Real.pi) - (j : ℝ)| * (2 * Real.pi) =
      |x - (j : ℝ) * (2 * Real.pi)| := by
    calc
      _ = |(x / (2 * Real.pi) - (j : ℝ)) * (2 * Real.pi)| := by
        rw [abs_mul, abs_of_pos hπ]
      _ = _ := by congr 1; field_simp
  simpa only [he, periodDistance] using h

theorem periodDistance_le_pi (x : ℝ) : periodDistance x ≤ Real.pi := by
  have hπ : 0 < 2 * Real.pi := by positivity
  have h := mul_le_mul_of_nonneg_right (abs_sub_round (x / (2 * Real.pi))) hπ.le
  have he : |x / (2 * Real.pi) - (round (x / (2 * Real.pi)) : ℝ)| *
      (2 * Real.pi) = periodDistance x := by
    calc
      _ = |(x / (2 * Real.pi) - (round (x / (2 * Real.pi)) : ℝ)) *
          (2 * Real.pi)| := by rw [abs_mul, abs_of_pos hπ]
      _ = _ := by unfold periodDistance; congr 1; field_simp
  rw [he] at h
  linarith

theorem periodDistance_sine_bound (x : ℝ) :
    periodDistance x ≤ Real.pi * |Real.sin (x / 2)| := by
  let k : ℤ := round (x / (2 * Real.pi))
  have ha : |(x - (k : ℝ) * (2 * Real.pi)) / 2| ≤ Real.pi / 2 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact div_le_div_of_nonneg_right (periodDistance_le_pi x) (by norm_num)
  have hs := Real.mul_abs_le_abs_sin ha
  have he : (x - (k : ℝ) * (2 * Real.pi)) / 2 = x / 2 - (k : ℝ) * Real.pi := by ring
  rw [he, Real.sin_sub_int_mul_pi, abs_mul, abs_zpow] at hs
  simp only [abs_neg, abs_one, one_zpow, one_mul] at hs
  have habs : |x / 2 - (k : ℝ) * Real.pi| = periodDistance x / 2 := by
    rw [← he, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    rfl
  rw [habs] at hs
  have hh := mul_le_mul_of_nonneg_left hs Real.pi_pos.le
  field_simp at hh
  linarith

/-- Combining a finite-sum bound and an inverse-square bound gives the
uniform interpolation across the points where the sine quotient has a
removable singularity. -/
theorem quadratic_two_scale_bound {F E L D C : ℝ}
    (hF : 0 ≤ F) (hE : 0 ≤ E) (hL : 0 < L) (hD : 0 ≤ D) (hC : 1 ≤ C)
    (hsmall : F ≤ L * E) (hlarge : F * (L * D) ^ 2 ≤ C * L * E) :
    F ≤ 4 * C * L * E / (1 + L * D) ^ 2 := by
  have hy : 0 ≤ L * D := mul_nonneg hL.le hD
  have hden : 0 < (1 + L * D) ^ 2 := sq_pos_of_pos (by linarith)
  apply (le_div_iff₀ hden).mpr
  rcases le_or_gt (L * D) 1 with h | h
  · have hs : (1 + L * D) ^ 2 ≤ 4 := by nlinarith
    have h₁ := mul_le_mul_of_nonneg_left hs hF
    have h₂ := mul_le_mul_of_nonneg_left hsmall (by norm_num : (0 : ℝ) ≤ 4)
    have h₃ := mul_le_mul_of_nonneg_right hC (mul_nonneg hL.le hE)
    nlinarith
  · have hs : (1 + L * D) ^ 2 ≤ 4 * (L * D) ^ 2 := by nlinarith
    have h₁ := mul_le_mul_of_nonneg_left hs hF
    nlinarith

/-- The exact quadratic Fejér weight from the paper, including the
removable points and an explicit universal constant. -/
theorem fejerKernel_norm_periodDistance {L : ℕ} (hL : 0 < L) (z : ℂ) :
    ‖fejerKernel L z‖ ≤
      4 * Real.pi ^ 2 * (L : ℝ) * Real.exp ((L : ℝ) * |z.im|) /
        (1 + (L : ℝ) * periodDistance z.re) ^ 2 := by
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  apply quadratic_two_scale_bound (norm_nonneg _) (Real.exp_pos _).le hLr
    (periodDistance_nonneg _) (by nlinarith [Real.two_le_pi])
    (fejerKernel_norm_finite hL z)
  by_cases hD : periodDistance z.re = 0
  · simp only [hD, mul_zero, zero_pow (by decide : 2 ≠ 0)]
    positivity
  have hDp : 0 < periodDistance z.re :=
    lt_of_le_of_ne (periodDistance_nonneg _) (Ne.symm hD)
  have hs := periodDistance_sine_bound z.re
  have hsin : Real.sin (z.re / 2) ≠ 0 := by
    intro he
    rw [he, abs_zero, mul_zero] at hs
    exact (not_le_of_gt hDp) hs
  have hbig := (le_div_iff₀
    (mul_pos hLr (sq_pos_of_ne_zero (abs_ne_zero.mpr hsin)))).mp
      (fejerKernel_norm_sine hL hsin)
  have hsq : periodDistance z.re ^ 2 ≤ Real.pi ^ 2 * |Real.sin (z.re / 2)| ^ 2 := by
    simpa only [mul_pow] using pow_le_pow_left₀ hDp.le hs 2
  have h₁ := mul_le_mul_of_nonneg_left hsq
    (mul_nonneg (norm_nonneg (fejerKernel L z)) (sq_nonneg (L : ℝ)))
  have h₂ := mul_le_mul_of_nonneg_left hbig
    (mul_nonneg (sq_nonneg Real.pi) hLr.le)
  nlinarith

end
end LinIsing.UISDC.EqualRatio.Fourier

/- BoundaryJets.Tails.FejerPartition -/
namespace LinIsing.UISDC.EqualRatio.Fourier
noncomputable section
open scoped BigOperators
set_option maxHeartbeats 1000000

def fejerHat (L : ℕ) (x : ℝ) : ℝ := max (1-|x|/(L : ℝ)) 0

theorem fejerHat_nonneg (L : ℕ) (x : ℝ) : 0≤fejerHat L x := le_max_right _ _

theorem fejerHat_le_one {L : ℕ} (x : ℝ) : fejerHat L x≤1 := by
  unfold fejerHat
  apply max_le
  · have h : 0≤|x|/(L : ℝ) := by positivity
    linarith
  · norm_num

theorem fejerHat_zero_of_le {L : ℕ} (hL : 0<L) {x : ℝ}
    (hx : (L : ℝ)≤|x|) : fejerHat L x=0 := by
  unfold fejerHat
  apply max_eq_right
  have h : (1 : ℝ)≤|x|/(L : ℝ) :=
    (le_div_iff₀ (show (0 : ℝ)<L by exact_mod_cast hL)).mpr (by simpa using hx)
  linarith

theorem fejerHat_eq_of_abs_le {L : ℕ} (hL : 0<L) {x : ℝ}
    (hx : |x|≤L) : fejerHat L x=1-|x|/(L : ℝ) := by
  unfold fejerHat
  apply max_eq_left
  have h := (div_le_one (show (0 : ℝ)<L by exact_mod_cast hL)).mpr hx
  linarith

def fejerDirectionGroups (A L : ℕ) : Finset ℕ := Finset.range (A/L+2)

theorem fejerHat_two_neighbors {L B : ℕ} (hL : 0<L) :
    fejerHat L ((B : ℝ)-((B/L : ℕ) : ℝ)*(L : ℝ))+
      fejerHat L ((B : ℝ)-((B/L+1 : ℕ) : ℝ)*(L : ℝ))=1 := by
  have hLp : (0 : ℝ)<L := by exact_mod_cast hL
  have hR : (0 : ℝ)≤(B%L : ℕ) := Nat.cast_nonneg _
  have hRL : ((B%L : ℕ) : ℝ)<L := by exact_mod_cast Nat.mod_lt B hL
  have hB : (B : ℝ)=((B/L : ℕ) : ℝ)*(L : ℝ)+(B%L : ℕ) := by
    have hh : B=B/L*L+B%L := by simpa only [Nat.mul_comm L (B/L)] using (Nat.div_add_mod B L).symm
    exact_mod_cast hh
  have he1 : (B : ℝ)-((B/L : ℕ) : ℝ)*(L : ℝ)=(B%L : ℕ) := by linarith
  have he2 : (B : ℝ)-((B/L+1 : ℕ) : ℝ)*(L : ℝ)=(B%L : ℕ)-(L : ℝ) := by
    push_cast
    nlinarith
  rw [he1,he2,fejerHat_eq_of_abs_le hL (by simpa only [abs_of_nonneg hR] using hRL.le),
    fejerHat_eq_of_abs_le hL (by rw [abs_of_nonpos (by linarith)]; linarith)]
  rw [abs_of_nonneg hR,abs_of_nonpos (by linarith : ((B%L : ℕ) : ℝ)-(L : ℝ)≤0)]
  field_simp
  ring

theorem fejerHat_vanish_away_neighbors {L B k : ℕ} (hL : 0<L)
    (hk : k≠B/L) (hk1 : k≠B/L+1) :
    fejerHat L ((B : ℝ)-(k : ℝ)*(L : ℝ))=0 := by
  have hLp : (0 : ℝ)<L := by exact_mod_cast hL
  have hR : (0 : ℝ)≤(B%L : ℕ) := Nat.cast_nonneg _
  have hRL : ((B%L : ℕ) : ℝ)<L := by exact_mod_cast Nat.mod_lt B hL
  have hB : (B : ℝ)=((B/L : ℕ) : ℝ)*(L : ℝ)+(B%L : ℕ) := by
    have hh : B=B/L*L+B%L := by simpa only [Nat.mul_comm L (B/L)] using (Nat.div_add_mod B L).symm
    exact_mod_cast hh
  apply fejerHat_zero_of_le hL
  rcases lt_or_gt_of_ne hk with h | h
  · have hkn : (k : ℝ)+1≤((B/L : ℕ) : ℝ) := by exact_mod_cast h
    have hh := mul_le_mul_of_nonneg_right hkn hLp.le
    have hpos : (L : ℝ)≤(B : ℝ)-(k : ℝ)*(L : ℝ) := by nlinarith
    exact hpos.trans (le_abs_self _)
  · have hkn : ((B/L : ℕ) : ℝ)+2≤(k : ℝ) := by
      exact_mod_cast (show B/L+2≤k by omega)
    have hh := mul_le_mul_of_nonneg_right hkn hLp.le
    have hneg : (L : ℝ)≤-((B : ℝ)-(k : ℝ)*(L : ℝ)) := by nlinarith
    exact hneg.trans (neg_le_abs _)

/-- Exact partition of unity over all groups that can meet [0,A]. -/
theorem fejer_direction_partition {A L B : ℕ} (hL : 0<L) (hB : B≤A) :
    (∑ k∈fejerDirectionGroups A L,fejerHat L ((B : ℝ)-(k : ℝ)*(L : ℝ)))=1 := by
  have hq : B/L≤A/L := Nat.div_le_div_right hB
  have hs : ({B/L,B/L+1} : Finset ℕ)⊆fejerDirectionGroups A L := by
    intro k hk
    rcases Finset.mem_insert.mp hk with rfl | hk
    · exact Finset.mem_range.mpr (by omega)
    · have he : k=B/L+1 := Finset.mem_singleton.mp hk
      subst k
      exact Finset.mem_range.mpr (by omega)
  have he : (∑ k∈fejerDirectionGroups A L,fejerHat L ((B : ℝ)-(k : ℝ)*(L : ℝ))) =
      ∑ k∈({B/L,B/L+1} : Finset ℕ),fejerHat L ((B : ℝ)-(k : ℝ)*(L : ℝ)) := by
    symm
    apply Finset.sum_subset hs
    intro k _ hk
    apply fejerHat_vanish_away_neighbors hL
    · intro he
      exact hk (Finset.mem_insert.mpr (Or.inl he))
    · intro he
      exact hk (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr he)))
  rw [he,Finset.sum_pair (by omega : B/L≠B/L+1)]
  exact fejerHat_two_neighbors hL

/-- A finite signed shell can be grouped without altering any endpoint
weight. This applies equally to the half-weighted sector endpoints. -/
theorem fejer_direction_grouping {A L : ℕ} (hL : 0<L)
    (w : ℕ → ℂ) (f : ℕ → ℂ) :
    (∑ B∈Finset.range (A+1),w B*f B)=
      ∑ k∈fejerDirectionGroups A L,∑ B∈Finset.range (A+1),
        (fejerHat L ((B : ℝ)-(k : ℝ)*(L : ℝ)) : ℂ)*w B*f B := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro B hB
  rw [← Finset.sum_mul,← Finset.sum_mul]
  have hpart := fejer_direction_partition hL (Nat.le_of_lt_succ (Finset.mem_range.mp hB))
  have hpartC : (∑ k∈fejerDirectionGroups A L,
      (fejerHat L ((B : ℝ)-(k : ℝ)*(L : ℝ)) : ℂ))=1 := by exact_mod_cast hpart
  rw [hpartC,one_mul]

end
end LinIsing.UISDC.EqualRatio.Fourier

/- BoundaryJets.Tails.FejerFourierTriangle -/
namespace LinIsing.UISDC.EqualRatio.Fourier
noncomputable section
open scoped BigOperators
set_option maxHeartbeats 1000000

theorem sum_integer_difference_reflect (F : ℤ → ℂ) (L : ℕ) :
    (∑ i∈Finset.range L,F ((L : ℤ)-(i : ℤ)))=
      ∑ i∈Finset.range L,F ((i+1 : ℕ) : ℤ) := by
  calc
    _ = ∑ i∈Finset.range L,F ((L-1-i+1 : ℕ) : ℤ) := by
      apply Finset.sum_congr rfl
      intro i hi
      congr 1
      have hi' := Finset.mem_range.mp hi
      omega
    _ = _ := Finset.sum_range_reflect (fun i : ℕ => F ((i+1 : ℕ) : ℤ)) L

theorem fejer_finite_difference_multiplicities (F : ℤ → ℂ) (L : ℕ) :
    (∑ i∈Finset.range L,∑ j∈Finset.range L,F ((i : ℤ)-(j : ℤ)))=
      (L : ℂ)*F 0+∑ i∈Finset.range L,
        ((L : ℂ)-(i : ℂ)-1)*(F ((i+1 : ℕ) : ℤ)+F (-((i+1 : ℕ) : ℤ))) := by
  induction L with
  | zero => simp
  | succ L ih =>
    have hpos := sum_integer_difference_reflect F L
    have hneg := sum_integer_difference_reflect (fun k => F (-k)) L
    have hneg' : (∑ i∈Finset.range L,F ((i : ℤ)-(L : ℤ)))=
        ∑ i∈Finset.range L,F (-((i+1 : ℕ) : ℤ)) := by
      convert hneg using 2
      congr 1
      ring
    have hdouble :
        (∑ i∈Finset.range (L+1),∑ j∈Finset.range (L+1),F ((i : ℤ)-(j : ℤ)))=
        (∑ i∈Finset.range L,∑ j∈Finset.range L,F ((i : ℤ)-(j : ℤ)))+
          (∑ i∈Finset.range L,F ((i : ℤ)-(L : ℤ)))+
          (∑ j∈Finset.range L,F ((L : ℤ)-(j : ℤ)))+F 0 := by
      simp only [Finset.sum_range_succ,Finset.sum_add_distrib,sub_self]
      ring
    have htriangle :
        (∑ i∈Finset.range (L+1),(((L+1 : ℕ) : ℂ)-(i : ℂ)-1)*(F ((i+1 : ℕ) : ℤ)+F (-((i+1 : ℕ) : ℤ))))=
        (∑ i∈Finset.range L,((L : ℂ)-(i : ℂ)-1)*
          (F ((i+1 : ℕ) : ℤ)+F (-((i+1 : ℕ) : ℤ))))+
          ∑ i∈Finset.range L,(F ((i+1 : ℕ) : ℤ)+F (-((i+1 : ℕ) : ℤ))) := by
      rw [Finset.sum_range_succ]
      simp only [Nat.cast_add,Nat.cast_one,add_sub_cancel_left,sub_self,zero_mul,add_zero]
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    change (∑ i∈Finset.range (L+1),∑ j∈Finset.range (L+1),F ((i : ℤ)-(j : ℤ))) = _
    rw [hdouble,ih,hneg',hpos]
    rw [htriangle,Finset.sum_add_distrib]
    push_cast
    ring

/-- The actual finite Fejér kernel has the triangular Fourier
coefficients L-|b|, including the zero coefficients at ±L. -/
theorem fejerKernel_triangular {L : ℕ} (hL : 0<L) (z : ℂ) :
    fejerKernel L z=1+∑ b∈Finset.range L,
      (1-((b+1 : ℕ) : ℂ)/(L : ℂ))*
        (Complex.exp (((b+1 : ℕ) : ℂ)*Complex.I*z)+
          Complex.exp (-(((b+1 : ℕ) : ℂ)*Complex.I*z))) := by
  have hLc : (L : ℂ)≠0 := by exact_mod_cast hL.ne'
  have h := fejer_finite_difference_multiplicities
    (fun k : ℤ => Complex.exp ((k : ℂ)*Complex.I*z)) L
  simp only [Int.cast_sub,Int.cast_natCast,Int.cast_neg,Int.cast_zero,
    zero_mul,Complex.exp_zero,mul_one] at h
  unfold fejerKernel
  rw [h,add_div,div_self hLc,Finset.sum_div]
  congr 1
  apply Finset.sum_congr rfl
  intro b _
  push_cast
  field_simp
  ring

end
end LinIsing.UISDC.EqualRatio.Fourier

/- BoundaryJets.Tails.FejerWindow -/
namespace LinIsing.UISDC.EqualRatio.Fourier
noncomputable section
open scoped BigOperators
set_option maxHeartbeats 1200000

theorem fejerHat_neg (L : ℕ) (x : ℝ) : fejerHat L (-x)=fejerHat L x := by
  simp only [fejerHat,abs_neg]

theorem fejerHat_nat {L b : ℕ} (hL : 0<L) (hb : b≤L) :
    (fejerHat L (b : ℝ) : ℂ)=1-(b : ℂ)/(L : ℂ) := by
  rw [fejerHat_eq_of_abs_le hL (by
    rw [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) b)]
    exact_mod_cast hb)]
  rw [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) b)]
  push_cast
  rfl

theorem fejer_window_triangle {L : ℕ} (hL : 0<L) (F : ℤ → ℂ) :
    (∑ b∈Finset.range (2*L+1),
      (fejerHat L ((b : ℝ)-(L : ℝ)) : ℂ)*F ((b : ℤ)-(L : ℤ)))=
      F 0+∑ b∈Finset.range L,(1-((b+1 : ℕ) : ℂ)/(L : ℂ))*
        (F ((b+1 : ℕ) : ℤ)+F (-((b+1 : ℕ) : ℤ))) := by
  let H := fun b : ℕ =>
    (fejerHat L ((b : ℝ)-(L : ℝ)) : ℂ)*F ((b : ℤ)-(L : ℤ))
  have hneg : (∑ b∈Finset.range L,H b)=
      ∑ b∈Finset.range L,(1-((b+1 : ℕ) : ℂ)/(L : ℂ))*F (-((b+1 : ℕ) : ℤ)) := by
    rw [← Finset.sum_range_reflect H L]
    apply Finset.sum_congr rfl
    intro b hb
    have hbL := Finset.mem_range.mp hb
    have heR : ((L-1-b : ℕ) : ℝ)-(L : ℝ) = -((b+1 : ℕ) : ℝ) := by
      have he : L-1-b+(b+1)=L := by omega
      have he' : ((L-1-b : ℕ) : ℝ)+((b+1 : ℕ) : ℝ)=(L : ℝ) := by exact_mod_cast he
      linarith
    have heI : ((L-1-b : ℕ) : ℤ)-(L : ℤ) = -((b+1 : ℕ) : ℤ) := by omega
    dsimp only [H]
    rw [heR,heI,fejerHat_neg,fejerHat_nat hL (by omega : b+1≤L)]
  have hpos : (∑ b∈Finset.range (L+1),H (L+b))=
      F 0+∑ b∈Finset.range L,(1-((b+1 : ℕ) : ℂ)/(L : ℂ))*F ((b+1 : ℕ) : ℤ) := by
    rw [Finset.sum_range_succ']
    have hzero : H (L+0)=F 0 := by simp [H,fejerHat]
    rw [hzero,add_comm (∑ b∈Finset.range L,H (L+(b+1))) (F 0)]
    congr 1
    apply Finset.sum_congr rfl
    intro b hb
    have hbL := Finset.mem_range.mp hb
    dsimp only [H]
    rw [show ((L+(b+1) : ℕ) : ℝ)-(L : ℝ)=((b+1 : ℕ) : ℝ) by push_cast; ring,
      show ((L+(b+1) : ℕ) : ℤ)-(L : ℤ)=((b+1 : ℕ) : ℤ) by omega,
      fejerHat_nat hL (by omega : b+1≤L)]
  change (∑ b∈Finset.range (2*L+1),H b)=_
  rw [show 2*L+1=L+(L+1) by omega,Finset.sum_range_add,hneg,hpos]
  simp_rw [mul_add,Finset.sum_add_distrib]
  ring

/-- An actual triangular direction window of length 2L+1 has the exact
Fejér factor, including the negative-frequency branch. -/
theorem fejer_window_exponential {L : ℕ} (hL : 0<L) (z : ℂ) :
    (∑ b∈Finset.range (2*L+1),
      (fejerHat L ((b : ℝ)-(L : ℝ)) : ℂ)*
        Complex.exp (((b : ℂ)-(L : ℂ))*Complex.I*z))=fejerKernel L z := by
  have h := fejer_window_triangle hL (fun k : ℤ => Complex.exp ((k : ℂ)*Complex.I*z))
  simp only [Int.cast_sub,Int.cast_natCast,Int.cast_zero,zero_mul,Complex.exp_zero,
    Int.cast_neg,neg_mul] at h
  rw [h,fejerKernel_triangular hL]

/-- The total mass of the triangular weights is exactly L. -/
theorem fejer_window_mass {L : ℕ} (hL : 0<L) :
    (∑ b∈Finset.range (2*L+1),fejerHat L ((b : ℝ)-(L : ℝ)))=(L : ℝ) := by
  have h := fejer_window_exponential hL (0 : ℂ)
  have hLc : (L : ℂ)≠0 := by exact_mod_cast hL.ne'
  simp only [mul_zero,Complex.exp_zero,mul_one,fejerKernel,Finset.sum_const,
    Finset.card_range,nsmul_eq_mul,mul_one,mul_div_cancel_right₀ (L : ℂ) hLc] at h
  exact_mod_cast h

end
end LinIsing.UISDC.EqualRatio.Fourier

/- BoundaryJets.Tails.FejerLocalization -/
namespace LinIsing.UISDC.EqualRatio.Fourier
noncomputable section
open scoped BigOperators
set_option maxHeartbeats 1000000

theorem periodDistance_add_le (x y : ℝ) :
    periodDistance x ≤ periodDistance y+|x-y| := by
  calc
    periodDistance x ≤ |x-(round (y/(2*Real.pi)) : ℝ)*(2*Real.pi)| :=
      periodDistance_minimal _ _
    _ ≤ |x-y|+|y-(round (y/(2*Real.pi)) : ℝ)*(2*Real.pi)| := by
      have he : x-(round (y/(2*Real.pi)) : ℝ)*(2*Real.pi) =
          (x-y)+(y-(round (y/(2*Real.pi)) : ℝ)*(2*Real.pi)) := by ring
      rw [he]
      exact abs_add_le _ _
    _ = _ := by unfold periodDistance; ring

theorem periodDistance_weight_transfer {x y L U : ℝ}
    (hL : 0≤L) (hU : 0≤U) (hxy : |x-y|≤U) :
    1+L*periodDistance x≤(1+L*U)*(1+L*periodDistance y) := by
  have hdist := (periodDistance_add_le x y).trans (add_le_add_right hxy _)
  have h := mul_le_mul_of_nonneg_left hdist hL
  have hcross : 0≤L^2*U*periodDistance y := by
    exact mul_nonneg (mul_nonneg (sq_nonneg L) hU) (periodDistance_nonneg y)
  nlinarith

/-- The exact quadratic localization survives a complex displacement
with imaginary part and real displacement both bounded by U. -/
theorem fejerKernel_localized {L : ℕ} (hL : 0<L) {z : ℂ} {x U D : ℝ}
    (hU : 0≤U) (_hD : 0≤D) (hre : |x-z.re|≤U) (him : |z.im|≤D*U) :
    ‖fejerKernel L z‖≤4*Real.pi^2*(L : ℝ)*
      Real.exp ((L : ℝ)*D*U)*(1+(L : ℝ)*U)^2/
        (1+(L : ℝ)*periodDistance x)^2 := by
  have hLp : (0 : ℝ)<L := by exact_mod_cast hL
  have hpx := periodDistance_nonneg x
  have hpy := periodDistance_nonneg z.re
  have hdenx : 0<(1+(L : ℝ)*periodDistance x)^2 := by positivity
  have hdeny : 0<(1+(L : ℝ)*periodDistance z.re)^2 := by positivity
  have hw := periodDistance_weight_transfer hLp.le hU hre
  have hw2 := pow_le_pow_left₀ (by positivity : 0≤1+(L : ℝ)*periodDistance x) hw 2
  have he : Real.exp ((L : ℝ)*|z.im|)≤Real.exp ((L : ℝ)*D*U) := by
    apply Real.exp_le_exp.mpr
    nlinarith
  have hb := fejerKernel_norm_periodDistance hL z
  apply (le_div_iff₀ hdenx).mpr
  have hby := (le_div_iff₀ hdeny).mp hb
  have h1 := mul_le_mul_of_nonneg_left hw2 (norm_nonneg (fejerKernel L z))
  have h2 := mul_le_mul_of_nonneg_right hby (sq_nonneg (1+(L : ℝ)*U))
  have h3 := mul_le_mul_of_nonneg_left he
    (show 0≤4*Real.pi^2*(L : ℝ)*(1+(L : ℝ)*U)^2 by positivity)
  simp only [mul_pow] at h1
  nlinarith

/-- A linear exponential and the quadratic Fejér displacement cost are
absorbed in half of the site Gaussian. The remaining constant has power N. -/
theorem fejer_gaussian_absorb {L A U V β D : ℝ} {N : ℕ}
    (hL : 0≤L) (hA : 0≤A) (hU : 0≤U) (hV : 0≤V)
    (hβ : 0<β) (hscale : L^2≤4*A)
    (hcauchy : U^2≤(N : ℝ)*V) :
    Real.exp (L*D*U)*(1+L*U)^2*Real.exp (-β*A*V)≤
      Real.exp (2*(D+2)^2/β)^N*Real.exp (-(β/2)*A*V) := by
  have hX : 0≤L*U := mul_nonneg hL hU
  have hpoly : (1+L*U)^2≤Real.exp (2*(L*U)) := by
    have h := pow_le_pow_left₀ (by linarith : 0≤1+L*U)
      (show 1+L*U≤Real.exp (L*U) by linarith [Real.add_one_le_exp (L*U)]) 2
    simpa only [← Real.exp_nat_mul,Nat.cast_ofNat] using h
  have hUV : (L*U)^2≤4*A*(N : ℝ)*V := by
    have h1 := mul_le_mul_of_nonneg_right hscale (sq_nonneg U)
    have h2 := mul_le_mul_of_nonneg_left hcauchy (by positivity : 0≤4*A)
    nlinarith
  have hyoung : (D+2)*L*U≤(β/2)*A*V+2*(D+2)^2/β*(N : ℝ) := by
    by_cases hN : N=0
    · subst N
      have hUz : U=0 := by simp only [Nat.cast_zero,zero_mul] at hcauchy; nlinarith
      simp only [hUz,mul_zero,Nat.cast_zero,add_zero]
      positivity
    · have hNp : (0 : ℝ)<N := by exact_mod_cast Nat.pos_of_ne_zero hN
      have hs := sq_nonneg (β*(L*U)-4*(D+2)*(N : ℝ))
      have hx := mul_le_mul_of_nonneg_left hUV (sq_nonneg β)
      apply (mul_le_mul_iff_left₀ hβ).mp
      have he : ((β/2)*A*V+2*(D+2)^2/β*(N : ℝ))*β =
          β^2*A*V/2+2*(D+2)^2*(N : ℝ) := by field_simp
      rw [he]
      apply (mul_le_mul_iff_right₀ (show 0<8*(N : ℝ) by positivity)).mp
      nlinarith
  calc
    _ ≤ Real.exp (L*D*U)*Real.exp (2*(L*U))*Real.exp (-β*A*V) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hpoly (Real.exp_nonneg _)) (Real.exp_nonneg _)
    _ = Real.exp ((D+2)*L*U-β*A*V) := by rw [← Real.exp_add,← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp (2*(D+2)^2/β*(N : ℝ)-(β/2)*A*V) := by
      apply Real.exp_le_exp.mpr
      linarith
    _ = _ := by rw [← Real.exp_nat_mul,← Real.exp_add]; congr 1; ring

/-- Literal centered angular variables satisfy the Cauchy bound needed
above, with no restriction on coincidences. -/
theorem angular_abs_sum_square_le (N : ℕ) (r : Fin N → ℝ) (c : ℝ) :
    (∑ i,|r i-c|)^2≤(N : ℝ)*(∑ i,(r i-c)^2) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun _ : Fin N => (1 : ℝ)) (fun i => |r i-c|)
  simpa only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,mul_one,sq_abs] using h

/-- The grouped Fourier factor on any true complex contour, with the
precise inverse-square distance to the N-particle stationary phase. -/
theorem fejer_gaussian_localization {L N : ℕ} (hL : 0<L)
    {A β D : ℝ} (hA : 0≤A) (hβ : 0<β) (hD : 0≤D)
    (hscale : (L : ℝ)^2≤4*A) (r : Fin N → ℝ) (c a : ℝ) (z : ℂ)
    (hre : z.re=a+∑ i,r i) (him : |z.im|≤D*∑ i,|r i-c|) :
    ‖fejerKernel L z‖*Real.exp (-β*A*∑ i,(r i-c)^2)≤
      (4*Real.pi^2*(L : ℝ)/(1+(L : ℝ)*periodDistance (a+(N : ℝ)*c))^2)*
        Real.exp (2*(D+2)^2/β)^N*Real.exp (-(β/2)*A*∑ i,(r i-c)^2) := by
  let U := ∑ i,|r i-c|
  let V := ∑ i,(r i-c)^2
  have hU : 0≤U := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hV : 0≤V := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hdiff : |a+(N : ℝ)*c-z.re|≤U := by
    rw [hre]
    have he : a+(N : ℝ)*c-(a+∑ i,r i) = -(∑ i,(r i-c)) := by
      rw [Finset.sum_sub_distrib]
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      ring
    rw [he,abs_neg]
    exact Finset.abs_sum_le_sum_abs _ _
  have hF := fejerKernel_localized hL hU hD hdiff him
  have hG := fejer_gaussian_absorb (D := D) (by positivity : (0 : ℝ)≤L) hA hU hV
    hβ hscale (angular_abs_sum_square_le N r c)
  have hC : 0≤4*Real.pi^2*(L : ℝ)/(1+(L : ℝ)*periodDistance (a+(N : ℝ)*c))^2 := by positivity
  have h1 := mul_le_mul_of_nonneg_right hF (Real.exp_nonneg (-β*A*V))
  have h2 := mul_le_mul_of_nonneg_left hG hC
  dsimp only [V] at h1 h2
  calc
    _ ≤ _ := h1
    _ ≤ _ := by convert h2 using 1 <;> ring

end
end LinIsing.UISDC.EqualRatio.Fourier

/- BoundaryJets.Tails.FejerSeparatedCenters -/
namespace LinIsing.UISDC.EqualRatio.Fourier
noncomputable section
open scoped BigOperators
set_option maxHeartbeats 1000000

def fejerLatticeWeight (k : ℤ) : ℝ := 1/(1+|(k : ℝ)|)^2

def fejerLatticeMass : ℝ := ∑' k : ℤ,fejerLatticeWeight k

theorem fejerLatticeWeight_summable : Summable fejerLatticeWeight := by
  have hs : Summable (fun n : ℕ => 1/((n+1 : ℕ) : ℝ)^2) :=
    (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by norm_num : 1<2))
  apply Summable.of_nat_of_neg
  · simpa only [fejerLatticeWeight,Int.cast_natCast,fun n : ℕ => abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n),
      Nat.cast_add,Nat.cast_one,add_comm] using hs
  · simpa only [fejerLatticeWeight,Int.cast_neg,Int.cast_natCast,abs_neg,
      fun n : ℕ => abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n),Nat.cast_add,Nat.cast_one,add_comm] using hs

theorem fejerLatticeMass_pos : 0<fejerLatticeMass := by
  apply lt_of_lt_of_le (show (0 : ℝ)<fejerLatticeWeight 0 by norm_num [fejerLatticeWeight])
  exact fejerLatticeWeight_summable.le_tsum 0 (fun k _ => by unfold fejerLatticeWeight; positivity)

theorem fejer_floor_weight {δ : ℝ} (hδ : 0<δ) (x : ℝ) :
    1/(1+|x|)^2≤(2+δ⁻¹)^2*fejerLatticeWeight ⌊x/δ⌋ := by
  have hp : x/δ≤|x|/δ := div_le_div_of_nonneg_right (le_abs_self x) hδ.le
  have hm : -(|x|/δ)≤x/δ := by
    have h := div_le_div_of_nonneg_right (neg_le_abs x) hδ.le
    rw [neg_div] at h
    linarith
  have hfloor : |(⌊x/δ⌋ : ℝ)|≤|x|/δ+1 := by
    apply abs_le.mpr
    constructor <;> linarith [Int.floor_le (x/δ),Int.lt_floor_add_one (x/δ)]
  have hweight : 1+|(⌊x/δ⌋ : ℝ)|≤(2+δ⁻¹)*(1+|x|) := by
    rw [show |x|/δ=|x| * δ⁻¹ by rfl] at hfloor
    nlinarith [abs_nonneg x,inv_pos.mpr hδ]
  have hsq := pow_le_pow_left₀ (by positivity : 0≤1+|(⌊x/δ⌋ : ℝ)|) hweight 2
  unfold fejerLatticeWeight
  rw [← div_eq_mul_one_div]
  apply (div_le_div_iff₀ (by positivity : 0<(1+|x|)^2)
    (by positivity : 0<(1+|(⌊x/δ⌋ : ℝ)|)^2)).mpr
  simpa only [one_mul,mul_pow] using hsq

theorem fejer_separated_sum {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (x : ι → ℝ) {δ : ℝ} (hδ : 0<δ)
    (hsep : ∀ i∈s,∀ j∈s,i≠j → δ≤|x i-x j|) :
    (∑ i∈s,1/(1+|x i|)^2)≤(2+δ⁻¹)^2*fejerLatticeMass := by
  have hinj : Set.InjOn (fun i => ⌊x i/δ⌋) ↑s := by
    intro i hi j hj he
    by_contra hne
    have hlt := Int.abs_sub_lt_one_of_floor_eq_floor he
    rw [← sub_div,abs_div,abs_of_pos hδ] at hlt
    have h := (div_lt_one hδ).mp hlt
    exact (not_lt_of_ge (hsep i hi j hj hne)) h
  calc
    _ ≤ ∑ i∈s,(2+δ⁻¹)^2*fejerLatticeWeight ⌊x i/δ⌋ :=
      Finset.sum_le_sum (fun i _ => fejer_floor_weight hδ (x i))
    _ = (2+δ⁻¹)^2*(∑ k∈s.image (fun i => ⌊x i/δ⌋),fejerLatticeWeight k) := by
      rw [← Finset.mul_sum,Finset.sum_image hinj]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (fejerLatticeWeight_summable.sum_le_tsum _ (fun k _ => by unfold fejerLatticeWeight; positivity))
      (sq_nonneg _)

/-- A finite set of possible nearest lattice periods gives a linear cost
in that set's cardinality, independent of the number of centers. -/
theorem fejer_periodic_separated_sum {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (p : Finset ℤ) (phase : ι → ℝ) {L δ : ℝ}
    (hL : 0<L) (hδ : 0<δ)
    (hsep : ∀ i∈s,∀ j∈s,i≠j → δ≤L*|phase i-phase j|)
    (hperiod : ∀ i∈s,round (phase i/(2*Real.pi))∈p) :
    (∑ i∈s,1/(1+L*periodDistance (phase i))^2)≤
      (p.card : ℝ)*(2+δ⁻¹)^2*fejerLatticeMass := by
  have hweight (i : ι) (hi : i∈s) :
      1/(1+L*periodDistance (phase i))^2≤
        ∑ k∈p,1/(1+|L*(phase i-(k : ℝ)*(2*Real.pi))|)^2 := by
    have h := Finset.single_le_sum
      (fun k (_ : k∈p) => by positivity : ∀ k∈p,0≤1/(1+|L*(phase i-(k : ℝ)*(2*Real.pi))|)^2)
      (hperiod i hi)
    simpa only [abs_mul,abs_of_pos hL,periodDistance] using h
  calc
    _ ≤ ∑ i∈s,∑ k∈p,1/(1+|L*(phase i-(k : ℝ)*(2*Real.pi))|)^2 :=
      Finset.sum_le_sum hweight
    _ = ∑ k∈p,∑ i∈s,1/(1+|L*(phase i-(k : ℝ)*(2*Real.pi))|)^2 := Finset.sum_comm
    _ ≤ ∑ _k∈p,(2+δ⁻¹)^2*fejerLatticeMass := by
      apply Finset.sum_le_sum
      intro k _
      apply fejer_separated_sum s (fun i => L*(phase i-(k : ℝ)*(2*Real.pi))) hδ
      intro i hi j hj hij
      have he : L*(phase i-(k : ℝ)*(2*Real.pi))-L*(phase j-(k : ℝ)*(2*Real.pi)) =
          L*(phase i-phase j) := by ring
      rw [he,abs_mul,abs_of_pos hL]
      exact hsep i hi j hj hij
    _ = _ := by simp only [Finset.sum_const,nsmul_eq_mul]; ring

end
end LinIsing.UISDC.EqualRatio.Fourier
