import IsingCommon.RealParticleSector
import Mathlib.Analysis.Normed.Group.Tannery

/-! Width-independent factorial majorant. All estimates apply simultaneously
to every particle number once the width exceeds a single threshold. -/
namespace LinIsing.UISDC.RealSpin.Particles
noncomputable section
open Curve Spin RealPlane External Mesh Filter
open scoped BigOperators Topology
variable {q : Phase} {x y : ℝ} {n d : ℕ}

theorem cylinder_eq (h : realPhase q x y) (a : ℕ) (b : ℤ) (w : ℕ) :
    cylinderPair x y (a,b) w = ∑' d,term q x y a b w d := by
  let s := (lists (len w)).image List.length
  have z (d : ℕ) (hd : d ∉ s) : term q x y a b w d = 0 := by
    rw [←sector_formula h]
    exact Finset.sum_eq_zero fun t ht => (hd (Finset.mem_image.mpr
      ⟨t,(Finset.mem_filter.mp ht).1,(sector_mem.mp ht).2⟩)).elim
  have k := congrArg Complex.re (all_widths h w a b)
  rw [tsum_eq_sum z]
  have e : ∀ t ∈ lists (len w),t.length ∈ s := fun t ht => Finset.mem_image_of_mem _ ht
  simp only [Complex.ofReal_re,Complex.re_sum,apply_ite Complex.re,Complex.zero_re] at k
  rw [k,← Finset.sum_fiberwise_of_maps_to (g:=List.length) e]
  exact Finset.sum_congr rfl fun d _ => sector_formula h a b w d

theorem average_bound [NeZero n] {f : (Fin d → ℝ) → ℝ} {B : ℝ} (h : ∀ z,|f z| ≤ B) :
    |average n f| ≤ B := by
  have hp : 0 < (n:ℝ)^d := by have := NeZero.pos n;positivity
  rw [average,abs_div,abs_of_pos hp,div_le_iff₀ hp]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => h _).trans_eq ?_)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_pow,mul_comm]

theorem leg_budget (h : realPhase q x y) : ∀ᶠ w in atTop,∀ θ, |leg x y w θ| ≤ 2 := by
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (eta_limit h) 1 one_pos] with w hw θ
  have k := hw _ (radial_mem h θ)
  change dist (1:ℝ) (leg x y w θ) < 1 at k
  rw [Real.dist_eq,abs_lt] at k
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem grid_budget (h : realPhase q x y) {w : ℕ} (hw : ∀ θ, |leg x y w θ| ≤ 2)
    (a : ℕ) (b : ℤ) (d : ℕ) :
    |average (len w) (corrected (d:=d) x y a b w)| ≤ (2 * budget x y)^d := by
  apply average_bound
  intro z
  rw [corrected,abs_mul,mul_pow]
  refine mul_le_mul ?_ (weighted_bound h a b z) (abs_nonneg _) (by positivity)
  simpa only [Finset.card_univ,Fintype.card_fin] using abs_prod_bound Finset.univ
    (fun i => leg x y w (z i)) (B:=2) (fun i _ => hw _)

def cap (q : Phase) (x y : ℝ) (a d : ℕ) :=
  (|realPrefix q (realP x y)| * 2*2^a) * ((4*budget x y)^d / d.factorial)

theorem cap_sum (q : Phase) (x y : ℝ) (a : ℕ) : Summable (cap q x y a) :=
  (Real.summable_pow_div_factorial (4*budget x y)).mul_left (|realPrefix q (realP x y)| * 2*2^a)

theorem term_budget (h : realPhase q x y) (a : ℕ) (b : ℤ) :
    ∀ᶠ w in atTop, ∀ d, ‖term q x y a b w d‖ ≤ cap q x y a d := by
  have ht : ∀ᶠ w in atTop, |(evenFan w).ft x y| < 2 :=
    (transfer_limit h).abs.eventually (gt_mem_nhds (by norm_num))
  have hr : ∀ᶠ w in atTop, |(evenFan w).Rt x y| < 2 :=
    (corr_limit h).abs.eventually (gt_mem_nhds (by norm_num))
  filter_upwards [ht,hr,leg_budget h] with w t r g d
  have hp := budget_pos h
  rw [term,cap,Real.norm_eq_abs]
  split
  · rw [common,abs_div,abs_mul,abs_mul,abs_mul,abs_pow,Nat.abs_cast]
    apply le_trans (b:=|realPrefix q (realP x y)| * 2*2^(a+d) * (2*budget x y)^d / d.factorial)
    · gcongr
      exact grid_budget h g a b d
    · rw [pow_add,mul_pow,mul_pow,show (4:ℝ)=2*2 by norm_num,mul_pow]
      exact le_of_eq (by ring)
  · rw [abs_zero]
    positivity

end
end LinIsing.UISDC.RealSpin.Particles
