import IsingCommon.UISDCLocalMidpointArithmetic

/-! Declaration-level support for the negative-edge model increment at 2571–2597. Each original mathematical claim, source range and license is recorded in midpoint-reuse-declarations.tsv. -/

namespace IsingBulk.Anisotropic.NegativeDominance
noncomputable section
open Filter
open scoped Topology
open IsingBulk.Anisotropic.NegativeNormalForm

theorem analytic_locally_linear_bound {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ z in 𝓝 (0 : ℂ), ‖f z - f 0‖ ≤ C * ‖z‖ := by
  let G := dslope f 0
  have hG : AnalyticAt ℂ G 0 := analyticAt_dslope_center hf
  have hb := hG.continuousAt.norm.eventually_lt continuousAt_const
    (show ‖G 0‖ < ‖G 0‖ + 1 by linarith)
  refine ⟨‖G 0‖ + 1, by positivity, ?_⟩
  filter_upwards [hb] with z hz
  have he := sub_smul_dslope f 0 z
  simp only [sub_zero, smul_eq_mul] at he
  rw [← he, norm_mul]
  dsimp [G] at hz
  nlinarith [norm_nonneg z]

end
end IsingBulk.Anisotropic.NegativeDominance

namespace IsingBulk.Anisotropic.NegativeDominance
noncomputable section

theorem tau_eq_sine_square (n : ℕ) :
    tau n = 2 * Real.sin (Real.pi / (2 * (n : ℝ)))^2 := by
  have hh := Real.sin_sq_eq_half_sub (Real.pi / (2 * (n : ℝ)))
  have he : 2 * (Real.pi / (2 * (n : ℝ))) = Real.pi / n := by ring
  rw [he] at hh
  unfold tau
  linarith

theorem log_tau_exact_sine_ratio (n : ℕ) (hn : 0 < n) :
    Real.log (tau n) = Real.log (Real.pi^2 / 2) - 2 * Real.log n +
      2 * Real.log (Real.sin (Real.pi / (2 * (n : ℝ))) / (Real.pi / (2 * (n : ℝ)))) := by
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hx : 0 < Real.pi / (2 * (n : ℝ)) := by positivity
  have hsin : Real.sin (Real.pi / (2 * (n : ℝ))) ≠ 0 := by
    have ht := tau_pos n hn
    rw [tau_eq_sine_square] at ht
    intro hz
    rw [hz] at ht
    norm_num at ht
  rw [tau_eq_sine_square, Real.log_mul (by norm_num) (pow_ne_zero _ hsin), Real.log_pow,
    Real.log_div hsin hx.ne', Real.log_div (pow_ne_zero _ Real.pi_ne_zero) (by norm_num),
    Real.log_pow, Real.log_div Real.pi_ne_zero (mul_ne_zero (by norm_num) hnr.ne'),
    Real.log_mul (by norm_num) hnr.ne']
  ring

end
end IsingBulk.Anisotropic.NegativeDominance

namespace IsingBulk.Anisotropic.NegativeDominance
noncomputable section
open Filter
open scoped Topology

theorem modelAnalyticError_bound (B0 Bn hn : ℂ) (n : ℕ) (hnpos : 0 < n) (hnodd : Odd n)
    (CB CH CT : ℝ)
    (hB : |Real.log ‖Bn‖ - Real.log ‖B0‖| ≤ CB / (n : ℝ)^2)
    (hH : |Real.log ‖hn‖| ≤ CH / (n : ℝ)^2)
    (hT : |Real.log (Real.pi^2 / 2) - 2 * Real.log n - Real.log (tau n)| ≤ CT / (n : ℝ)^2) :
    |modelAnalyticError B0 Bn hn n| ≤ CB + CH + CT := by
  have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hnpos
  have hnz : (n : ℝ) ≠ 0 := by linarith
  have ha := two_mul_alpha_add_one n hnodd
  have har : 2 * (alpha n : ℝ) + 1 = (n : ℝ)^2 := by exact_mod_cast (ha.trans (pow_two n).symm)
  have hsq : (1 : ℝ) ≤ (n : ℝ)^2 := by nlinarith
  have hap : 0 ≤ (alpha n : ℝ) := Nat.cast_nonneg _
  have h1 : |(alpha n : ℝ) - 1 / 2| ≤ (n : ℝ)^2 := by rw [abs_le]; constructor <;> nlinarith
  have h2 : |(alpha n : ℝ)| ≤ (n : ℝ)^2 := by rw [abs_of_nonneg hap]; nlinarith
  have h3 : |(alpha n : ℝ) - 1| ≤ (n : ℝ)^2 := by rw [abs_le]; constructor <;> nlinarith
  have aux (a u C : ℝ) (ha : |a| ≤ (n : ℝ)^2) (hu : |u| ≤ C / (n : ℝ)^2) : |a * u| ≤ C := by
    rw [abs_mul]
    calc
      _ ≤ (n : ℝ)^2 * (C / (n : ℝ)^2) :=
        mul_le_mul ha hu (abs_nonneg _) (by positivity)
      _ = C := by field_simp
  have hb := aux _ _ _ h1 hB
  have hh := aux _ _ _ h2 hH
  have ht := aux _ _ _ h3 hT
  let A := ((alpha n : ℝ) - 1 / 2) * (Real.log ‖Bn‖ - Real.log ‖B0‖)
  let D := (alpha n : ℝ) * Real.log ‖hn‖
  let T := ((alpha n : ℝ) - 1) * (Real.log (Real.pi^2 / 2) - 2 * Real.log n - Real.log (tau n))
  change |A - D - T| ≤ CB + CH + CT
  calc
    _ ≤ |A - D| + |T| := abs_sub _ _
    _ ≤ (|A| + |D|) + |T| := by linarith [abs_sub A D]
    _ ≤ _ := add_le_add (add_le_add hb hh) ht

end
end IsingBulk.Anisotropic.NegativeDominance

namespace IsingBulk.Anisotropic.NegativeDominance
noncomputable section
open Set

def logSineReciprocal (c x : ℝ) : ℝ := Real.log (Real.sin (c / x))
def logSineReciprocalD (c x : ℝ) : ℝ :=
  -c * Real.cos (c / x) / (x^2 * Real.sin (c / x))

theorem hasDerivAt_logSineReciprocal (c x : ℝ) (hx : x ≠ 0)
    (hs : Real.sin (c / x) ≠ 0) :
    HasDerivAt (logSineReciprocal c) (logSineReciprocalD c x) x := by
  have ha := (hasDerivAt_const x c).div (hasDerivAt_id x) hx
  have hsin := (Real.hasDerivAt_sin (c / x)).comp x ha
  have hh := (Real.hasDerivAt_log hs).comp x hsin
  convert hh using 1
  · rfl
  · dsimp [logSineReciprocalD]
    field_simp
    ring

theorem sin_pos_of_pos_le_half {u : ℝ} (hu : 0 < u) (hu1 : u ≤ 1 / 2) :
    0 < Real.sin u := by
  have hs := Real.sin_gt_sub_cube hu
  have hu2 : u^2 ≤ 1 / 4 := by nlinarith
  have hu3 := mul_le_mul_of_nonneg_left hu2 hu.le
  nlinarith

end
end IsingBulk.Anisotropic.NegativeDominance

namespace IsingBulk.Anisotropic.NegativeDominance
noncomputable section
open Filter
open scoped Topology

def physicalModel (B rootB : ℂ → ℂ) (phi : ℝ) (n j : ℕ) : ℂ :=
  model (B (tau n)) (rootB (tau n))
    (hessianFactor (B (tau n)) (Real.cos phi) (Real.sin phi) n) (Real.sin phi) n j

end
end IsingBulk.Anisotropic.NegativeDominance

namespace IsingBulk.Anisotropic.NegativeDominance
noncomputable section

def modelLogReal (Bn rootBn hn : ℂ) (s : ℝ) (n : ℕ) (j : ℝ) : ℝ :=
  modelOrderConstant Bn rootBn hn s n-j*Real.log (tau n)+gammaLogRealOrder (alpha n) j

theorem modelLogReal_nat (Bn rootBn hn : ℂ) (s : ℝ) (n j : ℕ)
    (hnpos : 0 < n) (hj : alpha n < j)
    (hB : Bn ≠ 0) (hr : rootBn ≠ 0) (hh : hn ≠ 0) (hs : s ≠ 0) :
    modelLogReal Bn rootBn hn s n j = Real.log ‖model Bn rootBn hn s n j‖ :=
  (log_norm_model_eq Bn rootBn hn s n j hnpos hj
    (modelPrefactor_ne_zero Bn rootBn hn s n hB hr hh hs hnpos)).symm

theorem modelLogReal_decomposition (B0 Bn rootBn hn : ℂ) (s : ℝ) (n : ℕ) (j : ℝ)
    (hnpos : 0 < n) (hnodd : Odd n) (hj : (alpha n : ℝ) < j)
    (hB : Bn ≠ 0) (hr : rootBn ≠ 0) (hh : hn ≠ 0) (hs : s ≠ 0)
    (hsq : rootBn^2 = Bn) :
    modelLogReal Bn rootBn hn s n j = entropyPart n +
      (alpha n : ℝ) * (modelQuadraticConstant B0 s - Real.log j) -
      j * Real.log (tau n) - (((n : ℝ) - 1) / 2) * Real.log Real.pi +
      modelAdditiveConstant B0 + gammaCorrection (alpha n) j + modelAnalyticError B0 Bn hn n := by
  unfold modelLogReal modelOrderConstant
  rw [log_norm_modelPrefactor Bn rootBn hn s n hB hr hh hs hnpos,
    log_norm_root_eq_half hsq, gammaLogRealOrder_eq_correction (alpha n) j hj]
  have ha := two_mul_alpha_add_one n hnodd
  have har : 2 * (alpha n : ℝ) + 1 = (n : ℝ)^2 := by exact_mod_cast (ha.trans (pow_two n).symm)
  unfold entropyPart particleLog modelQuadraticConstant modelAdditiveConstant modelAnalyticError
  push_cast
  have he : (alpha n : ℝ) = ((n : ℝ)^2 - 1) / 2 := by linarith
  rw [he]
  ring

end
end IsingBulk.Anisotropic.NegativeDominance

namespace IsingBulk.Anisotropic.NegativeDominance
noncomputable section
open scoped BigOperators

theorem log_unit_increment (x : ℝ) (hx : 0 < x) :
    0 ≤ Real.log (x+1)-Real.log x ∧
      x*(Real.log (x+1)-Real.log x) ≤ 1 := by
  have he : Real.log (x+1)-Real.log x = Real.log ((x+1)/x) :=
    (Real.log_div (by positivity) hx.ne').symm
  constructor
  · exact sub_nonneg.mpr (Real.log_le_log hx (by linarith))
  · rw [he]
    have h := Real.log_le_sub_one_of_pos (show 0 < (x+1)/x by positivity)
    have hh := mul_le_mul_of_nonneg_left h hx.le
    field_simp at hh
    nlinarith

end
end IsingBulk.Anisotropic.NegativeDominance

namespace IsingBulk.Anisotropic.NegativeDominance
noncomputable section

theorem log_increment_bounds (x d : ℝ) (hx : 0 < x) (hd : 0 ≤ d) :
    d/(x+d) ≤ Real.log (x+d)-Real.log x ∧
      Real.log (x+d)-Real.log x ≤ d/x := by
  have hxd : 0 < x+d := by linarith
  have h1 := Real.log_le_sub_one_of_pos (show 0 < (x+d)/x by positivity)
  have h2 := Real.log_le_sub_one_of_pos (show 0 < x/(x+d) by positivity)
  rw [Real.log_div hxd.ne' hx.ne'] at h1
  rw [Real.log_div hx.ne' hxd.ne'] at h2
  have he1 : (x+d)/x-1=d/x := by field_simp; ring
  have he2 : x/(x+d)-1= -d/(x+d) := by field_simp; ring
  rw [he1] at h1
  rw [he2] at h2
  rw [neg_div] at h2
  exact ⟨by linarith, h1⟩

end
end IsingBulk.Anisotropic.NegativeDominance

namespace IsingBulk.Anisotropic.NegativeDominance

theorem alpha_mono : Monotone alpha := by
  intro n m hnm
  unfold alpha
  apply Nat.div_le_div_right
  apply Nat.sub_le_sub_right
  exact Nat.mul_self_le_mul_self hnm

end IsingBulk.Anisotropic.NegativeDominance

namespace BoundaryJets.NegativeEdge
noncomputable section
open IsingBulk.Anisotropic.NegativeDominance Filter
open scoped Topology BigOperators

/-- The constant in the manuscript's selected derivative order. -/
def manuscriptCstar (B0 : ℂ) (s : ℝ) : ℝ :=
  -(3 / 4 : ℝ) - 3 / 2 * Real.log 2 + Real.log Real.pi +
    Real.log ‖B0‖ / 2 - Real.log |s|

theorem manuscriptCstar_eq (B0 : ℂ) (s : ℝ) :
    manuscriptCstar B0 s = -(3 / 4 + Real.log 2 / 2) +
      modelQuadraticConstant B0 s / 2 := by
  unfold manuscriptCstar modelQuadraticConstant
  rw [Real.log_div (pow_ne_zero _ Real.pi_ne_zero) (by norm_num), Real.log_pow]
  norm_num
  ring

end
end BoundaryJets.NegativeEdge

namespace BoundaryJets.NegativeEdge
noncomputable section
open IsingBulk.Anisotropic.NegativeDominance
open scoped BigOperators
set_option maxHeartbeats 1000000

theorem factorial_stirling_remainder_bounds (n : ℕ) (hn : 1 ≤ n) :
    (11 / 12 : ℝ) ≤ Real.log (n.factorial : ℝ) - ((n : ℝ) + 1 / 2) * Real.log n + n ∧
      Real.log (n.factorial : ℝ) - ((n : ℝ) + 1 / 2) * Real.log n + n ≤ 1 := by
  cases n with
  | zero => omega
  | succ k =>
    have hl := Stirling.log_stirlingSeq_bounded_by_constant k
    have hu := Stirling.log_stirlingSeq'_antitone (Nat.zero_le k)
    change Real.log (Stirling.stirlingSeq (k + 1)) ≤ Real.log (Stirling.stirlingSeq 1) at hu
    rw [Stirling.stirlingSeq_one,
      Real.log_div (Real.exp_ne_zero _) (by positivity), Real.log_exp,
      Real.log_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at hu
    have he := Stirling.log_stirlingSeq_formula (k + 1)
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by positivity),
      Real.log_div (by positivity) (Real.exp_ne_zero _), Real.log_exp] at he
    constructor <;> push_cast at * <;> linarith

theorem particleLog_unit_sharp_bounds (x : ℝ) (hx : 2 ≤ x) :
    (x + 1 / 2) * Real.log x + x / 2 ≤ particleLog (x + 1) - particleLog x ∧
      particleLog (x + 1) - particleLog x ≤ (x + 1 / 2) * Real.log x + x / 2 + 1 := by
  have hx0 : 0 < x := by linarith
  obtain ⟨hl, hu⟩ := log_increment_bounds x 1 hx0 (by norm_num)
  let d := Real.log (x + 1) - Real.log x
  let A := (x + 1) ^ 2 / 2 - 1
  have hd : 0 ≤ d := (log_unit_increment x hx0).1
  have hdl : 1 ≤ (x + 1) * d := by
    have h := (div_le_iff₀ (by linarith : 0 < x + 1)).mp hl
    simpa only [mul_comm] using h
  have hdu : x * d ≤ 1 := (log_unit_increment x hx0).2
  have hAl : x / 2 * (x + 1) ≤ A := by dsimp only [A]; nlinarith
  have hAu : A ≤ (x / 2 + 1) * x := by dsimp only [A]; nlinarith
  have hlow : x / 2 ≤ A * d := by
    have h1 := mul_le_mul_of_nonneg_left hdl (by positivity : 0 ≤ x / 2)
    have h2 := mul_le_mul_of_nonneg_right hAl hd
    nlinarith only [h1, h2]
  have hupp : A * d ≤ x / 2 + 1 := by
    have h1 := mul_le_mul_of_nonneg_left hdu (by positivity : 0 ≤ x / 2 + 1)
    have h2 := mul_le_mul_of_nonneg_right hAu hd
    nlinarith only [h1, h2]
  have he : particleLog (x + 1) - particleLog x =
      (x + 1 / 2) * Real.log x + A * d := by
    dsimp only [particleLog, A, d]
    ring
  rw [he]
  constructor <;> linarith

/-- The entropy increment has a bounded error, with the exact linear
constant. This is stronger than the old coarse `O(n)` increment estimate. -/
theorem entropyPart_unit_sharp (n : ℕ) (hn : 2 ≤ n) :
    |entropyPart (n + 1) - entropyPart n + (3 / 2 + Real.log 2) * (n : ℝ)| ≤ 1 := by
  obtain ⟨hfl, hfu⟩ := factorial_stirling_remainder_bounds n (by omega)
  obtain ⟨hpl, hpu⟩ := particleLog_unit_sharp_bounds n (by exact_mod_cast hn)
  have he := log_factorialProduct_succ n
  unfold entropyPart
  rw [he]
  push_cast
  rw [abs_le]
  constructor <;> linarith

theorem entropyPart_step_sharp (n d : ℕ) (hn : 2 ≤ n) :
    |entropyPart (n + d) - entropyPart n +
      (3 / 2 + Real.log 2) * ((d : ℝ) * n + (d : ℝ) * (d - 1) / 2)| ≤ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hs := entropyPart_unit_sharp (n + d) (by omega)
    have he : entropyPart (n + (d + 1)) - entropyPart n +
        (3 / 2 + Real.log 2) * (((d + 1 : ℕ) : ℝ) * n + ((d + 1 : ℕ) : ℝ) *
          (((d + 1 : ℕ) : ℝ) - 1) / 2) =
      (entropyPart (n + d) - entropyPart n +
        (3 / 2 + Real.log 2) * ((d : ℝ) * n + (d : ℝ) * (d - 1) / 2)) +
      (entropyPart (n + d + 1) - entropyPart (n + d) +
        (3 / 2 + Real.log 2) * ((n + d : ℕ) : ℝ)) := by
      rw [show n + (d + 1) = n + d + 1 by omega]
      push_cast
      ring
    rw [he]
    exact (abs_add_le _ _).trans (by exact_mod_cast add_le_add ih hs)

end
end BoundaryJets.NegativeEdge

namespace BoundaryJets.NegativeEdge
noncomputable section
open IsingBulk.Anisotropic.NegativeDominance
open scoped BigOperators
set_option maxHeartbeats 1200000

theorem log_difference_lower_bound {x y m : ℝ} (hm : 0<m) (hx : m≤x) (hy : m≤y) :
    |Real.log x-Real.log y|≤|x-y|/m := by
  have hxp : 0<x := hm.trans_le hx
  have hyp : 0<y := hm.trans_le hy
  have step (u v : ℝ) (hu : m≤u) (hv : m≤v) (huv : u≤v) :
      Real.log v-Real.log u≤(v-u)/m := by
    have hup : 0<u := hm.trans_le hu
    have hvp : 0<v := hm.trans_le hv
    have hh := Real.log_le_sub_one_of_pos (div_pos hvp hup)
    rw [Real.log_div hvp.ne' hup.ne'] at hh
    have he : v/u-1=(v-u)/u := by field_simp
    rw [he] at hh
    exact hh.trans (div_le_div_of_nonneg_left (sub_nonneg.mpr huv) hm hu)
  rcases le_total x y with hxy|hyx
  · rw [abs_of_nonpos (sub_nonpos.mpr (Real.log_le_log hxp hxy)),
      abs_of_nonpos (sub_nonpos.mpr hxy)]
    convert step x y hx hy hxy using 1 <;> ring
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hyp hyx)),
      abs_of_nonneg (sub_nonneg.mpr hyx)]
    exact step y x hy hx hyx

theorem gammaLogRealOrder_increment_midpoint (a b : ℕ) {j c : ℝ}
    (hj : ((a+b : ℕ) : ℝ)<j) (hc0 : (a : ℝ)≤c) (hc1 : c≤((a+b : ℕ) : ℝ)) :
    |gammaLogRealOrder (a+b) j-gammaLogRealOrder a j+(b : ℝ)*Real.log (j-c)|≤
      (b : ℝ)^2/(j-((a+b : ℕ) : ℝ)) := by
  have hm : 0<j-((a+b : ℕ) : ℝ) := sub_pos.mpr hj
  have he : gammaLogRealOrder (a+b) j-gammaLogRealOrder a j+(b : ℝ)*Real.log (j-c)=
      ∑ k∈Finset.range b, (Real.log (j-c)-Real.log (j-((a+k : ℕ) : ℝ))) := by
    unfold gammaLogRealOrder
    rw [Finset.sum_range_add, Finset.sum_sub_distrib]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  rw [he]
  calc
    _≤∑ k∈Finset.range b, |Real.log (j-c)-Real.log (j-((a+k : ℕ) : ℝ))| :=
      Finset.abs_sum_le_sum_abs _ _
    _≤∑ _k∈Finset.range b, (b : ℝ)/(j-((a+b : ℕ) : ℝ)) := by
      apply Finset.sum_le_sum
      intro k hk
      have hk0 : (a : ℝ)≤((a+k : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right a k
      have hk1 : ((a+k : ℕ) : ℝ)≤((a+b : ℕ) : ℝ) := by
        exact_mod_cast (show a+k≤a+b by have := Finset.mem_range.mp hk; omega)
      have hh := log_difference_lower_bound hm (by linarith : j-((a+b : ℕ) : ℝ)≤j-c)
        (by linarith : j-((a+b : ℕ) : ℝ)≤j-((a+k : ℕ) : ℝ))
      have hab : |(j-c)-(j-((a+k : ℕ) : ℝ))|≤(b : ℝ) := by
        rw [abs_le]
        push_cast at hk0 hk1 hc0 hc1 ⊢
        constructor <;> linarith
      exact hh.trans (div_le_div_of_nonneg_right hab hm.le)
    _=_ := by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

theorem gamma_particle_step_midpoint (n p : ℕ) (hp : 0<p) (ho : Odd n)
    {j : ℝ} (hj : (alpha (n+2*p) : ℝ)<j) :
    let x : ℝ := n+p
    |(gammaLogRealOrder (alpha (n+2*p)) j-gammaLogRealOrder (alpha n) j)/(2*p)+
      x*Real.log (j-(x^2-1)/2)|≤
        (2*p)*x^2/(j-(alpha (n+2*p) : ℝ)) := by
  dsimp only
  have hstep := alpha_even_step n p ho
  rw [Nat.add_assoc] at hstep
  have ha : 2*(alpha n : ℝ)+1=(n : ℝ)^2 := by
    exact_mod_cast (two_mul_alpha_add_one n ho).trans (pow_two n).symm
  have hb : ((2*p*n+2*p^2 : ℕ) : ℝ)=(2*p)*((n : ℝ)+p) := by push_cast; ring
  have ha' : (alpha (n+2*p) : ℝ)=alpha n+(2*p)*((n : ℝ)+p) := by
    rw [hstep, Nat.cast_add, hb]
  have hmid0 : (alpha n : ℝ)≤(((n : ℝ)+p)^2-1)/2 := by
    nlinarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) p]
  have hmid1 : (((n : ℝ)+p)^2-1)/2≤(alpha (n+2*p) : ℝ) := by
    nlinarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) p]
  have hh := gammaLogRealOrder_increment_midpoint (alpha n) (2*p*n+2*p^2)
    (j := j) (c := (((n : ℝ)+p)^2-1)/2)
    (by rw [← hstep]; exact hj) hmid0 (by rw [← hstep]; exact hmid1)
  rw [← hstep, hb] at hh
  have hpR : (0 : ℝ)<2*p := by positivity
  have hd := div_le_div_of_nonneg_right hh hpR.le
  convert hd using 1
  · calc
      _=|(gammaLogRealOrder (alpha (n+2*p)) j-gammaLogRealOrder (alpha n) j+
          (2*p)*((n : ℝ)+p)*Real.log (j-(((n : ℝ)+p)^2-1)/2))/(2*p)| := by
        congr 1
        field_simp
      _=_ := by rw [abs_div, abs_of_pos hpR]
  · field_simp

end
end BoundaryJets.NegativeEdge
