import IsingCommon.RealReplicaCone

/-! Finite replica expectation identities in the same normalization as
`BoundaryJets.Physical.thirdCumulant`. -/
namespace LinIsing.UISDC.RealSpin.Replica
noncomputable section
open BoundaryJets.Physical IsingBulk.Anisotropic.PhysicalField Graph
open scoped BigOperators
variable {Ω : Type} [Fintype Ω]

def square (p : Ω → ℝ) (w : Ω × Ω) := p w.1 * p w.2
def plus (A : Ω → ℝ) (w : Ω × Ω) := A w.1 + A w.2
def minus (A : Ω → ℝ) (w : Ω × Ω) := A w.1 - A w.2

theorem norm_square {p : Ω → ℝ} (hp : ∑ s, p s = 1) : ∑ w, square p w = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [square, ← Finset.mul_sum, hp, mul_one]

theorem norm_weight [Nonempty Ω] (H : Ω → ℝ) : ∑ w, Graph.weights H w = 1 := by
  have h : 0 < ∑ w, Real.exp (H w) := Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  simp only [Graph.weights, ← Finset.sum_div, div_self h.ne']

theorem avg_split (p A B : Ω → ℝ) :
    mean (square p) (fun w => A w.1 * B w.2) = mean p A * mean p B := by
  unfold mean
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [square]
  ring

theorem avg_add (p A B : Ω → ℝ) :
    mean p (fun w => A w + B w) = mean p A + mean p B := by
  simp only [mean, mul_add, Finset.sum_add_distrib]

theorem avg_neg (p A : Ω → ℝ) : mean p (fun w => -A w) = - mean p A := by
  simp only [mean, mul_neg, Finset.sum_neg_distrib]

theorem avg_one {p : Ω → ℝ} (hp : ∑ s, p s = 1) : mean p (fun _ => 1) = 1 := by
  simp [mean, hp]

theorem avg_l {p : Ω → ℝ} (hp : ∑ s, p s = 1) (A : Ω → ℝ) :
    mean (square p) (fun w => A w.1) = mean p A := by
  simpa only [avg_one hp, mul_one] using avg_split p A (fun _ => 1)

theorem avg_r {p : Ω → ℝ} (hp : ∑ s, p s = 1) (A : Ω → ℝ) :
    mean (square p) (fun w => A w.2) = mean p A := by
  simpa only [avg_one hp, one_mul] using avg_split p (fun _ => 1) A

theorem avg_plus {p : Ω → ℝ} (hp : ∑ s, p s = 1) (A : Ω → ℝ) :
    mean (square p) (plus A) = 2 * mean p A := by
  unfold plus
  rw [avg_add, avg_l hp, avg_r hp, two_mul]

theorem avg_minus {p : Ω → ℝ} (hp : ∑ s, p s = 1) (A : Ω → ℝ) :
    mean (square p) (minus A) = 0 := by
  unfold minus
  simp only [sub_eq_add_neg, avg_add, avg_neg, avg_l hp, avg_r hp, add_neg_cancel]

theorem avg_minus_minus {p : Ω → ℝ} (hp : ∑ s, p s = 1) (A B : Ω → ℝ) :
    mean (square p) (fun w => minus A w * minus B w) = 2 * covariance p A B := by
  have h : (fun w => minus A w * minus B w) = fun w : Ω × Ω =>
      A w.1 * B w.1 + A w.2 * B w.2 + -(A w.1 * B w.2) + -(B w.1 * A w.2) := by
    funext w
    unfold minus
    ring
  rw [h]
  simp only [avg_add, avg_neg, avg_split, avg_l hp (fun w => A w * B w),
    avg_r hp (fun w => A w * B w), covariance]
  ring

set_option maxHeartbeats 750000 in
theorem avg_three {p : Ω → ℝ} (hp : ∑ s, p s = 1) (A B C : Ω → ℝ) :
    mean (square p) (fun w => plus A w * minus B w * minus C w) =
      2 * (mean p (fun w => A w * B w * C w) -
        mean p (fun w => A w * B w) * mean p C -
        mean p (fun w => A w * C w) * mean p B +
        mean p A * mean p (fun w => B w * C w)) := by
  have h : (fun w => plus A w * minus B w * minus C w) = fun w : Ω × Ω =>
      A w.1 * B w.1 * C w.1 + A w.2 * B w.2 * C w.2 +
      -(A w.1 * B w.1 * C w.2) + -(C w.1 * (A w.2 * B w.2)) +
      -(A w.1 * C w.1 * B w.2) + -(B w.1 * (A w.2 * C w.2)) +
      A w.1 * (B w.2 * C w.2) + B w.1 * C w.1 * A w.2 := by
    funext w
    unfold plus minus
    ring
  rw [h]
  simp only [avg_add, avg_neg, avg_l hp (fun w => A w * B w * C w),
    avg_r hp (fun w => A w * B w * C w), avg_split p (fun w => A w * B w) C,
    avg_split p C (fun w => A w * B w), avg_split p (fun w => A w * C w) B,
    avg_split p B (fun w => A w * C w), avg_split p A (fun w => B w * C w),
    avg_split p (fun w => B w * C w) A]
  ring

theorem four_to_cumulant {p : Ω → ℝ} (hp : ∑ s, p s = 1) (A B C : Ω → ℝ) :
    mean (square (square p)) (fun w => minus (plus A) w * plus (minus B) w *
      (-minus (minus C) w)) = -4 * thirdCumulant p A B C := by
  have h : (fun w => minus (plus A) w * plus (minus B) w * (-minus (minus C) w)) =
      fun w => -(plus (minus B) w * minus (plus A) w * minus (minus C) w) := by
    funext w
    ring
  rw [h, avg_neg, avg_three (norm_square hp), avg_minus hp, avg_minus hp, avg_plus hp,
    avg_minus_minus hp, thirdCumulant_expanded]
  have e : (fun w => minus B w * plus A w * minus C w) =
      fun w => plus A w * minus B w * minus C w := by funext w; ring
  rw [e, avg_three hp]
  unfold covariance
  ring

end
end LinIsing.UISDC.RealSpin.Replica
