import IsingCommon.UISDCLocalSaddleSlope

/-! Summing the actual centered adjacent slope at lines 2604–2611.
The signed quadratic loss is integrated by the exact midpoint identity,
in both directions from the selected particle count. -/
namespace LinIsing.UISDC.Negative
noncomputable section
open Set Filter
open scoped Topology

theorem right_midpoint_loss {c j n a b u v E C : ℝ}
    (hj : 0<j) (hn : 0<n) (hna : n≤a) (hab : a<b) (hb : b^2≤j)
    (hlog : 2*(Real.log 2+2+2*c)≤Real.log j) (hcenter : |realSlope c j n|≤C)
    (hstep : |(v-u)/(b-a)-realSlope c j ((a+b)/2)|≤E) :
    v-u ≤ -(Real.log j/4)*((b-n)^2-(a-n)^2)+(C+E)*(b-a) := by
  let x := (a+b)/2
  have hnx : n≤x := by dsimp only [x];linarith
  have hxb : x≤b := by dsimp only [x];linarith
  have hs := realSlope_interval hj hn hnx ((pow_le_pow_left₀ (hn.le.trans hnx) hxb 2).trans hb) hlog
  have hq : (v-u)/(b-a)≤C+E-(Real.log j/2)*(x-n) := by
    linarith [(abs_le.mp hcenter).2,(abs_le.mp hstep).2]
  calc
    _ ≤ (C+E-(Real.log j/2)*(x-n))*(b-a) := (div_le_iff₀ (sub_pos.mpr hab)).mp hq
    _ = _ := by dsimp only [x];ring

theorem left_midpoint_loss {c j n a b u v E C : ℝ}
    (hj : 0<j) (ha : 0<a) (hab : a<b) (hbn : b≤n) (hn : n^2≤j)
    (hlog : 2*(Real.log 2+2+2*c)≤Real.log j) (hcenter : |realSlope c j n|≤C)
    (hstep : |(v-u)/(b-a)-realSlope c j ((a+b)/2)|≤E) :
    u-v ≤ -(Real.log j/4)*((a-n)^2-(b-n)^2)+(C+E)*(b-a) := by
  let x := (a+b)/2
  have hax : a≤x := by dsimp only [x];linarith
  have hxn : x≤n := by dsimp only [x];linarith
  have hs := realSlope_interval hj (ha.trans_le hax) hxn hn hlog
  have hq : (u-v)/(b-a)≤C+E-(Real.log j/2)*(n-x) := by
    rw [show u-v=-(v-u) by ring,neg_div]
    linarith [(abs_le.mp hcenter).1,(abs_le.mp hstep).1]
  calc
    _ ≤ (C+E-(Real.log j/2)*(n-x))*(b-a) := (div_le_iff₀ (sub_pos.mpr hab)).mp hq
    _ = _ := by dsimp only [x];ring

theorem telescope_grid_loss (f g : ℕ→ℝ) (k : ℕ) :
    (∀ i<k, f (i+1)-f i≤g (i+1)-g i) → f k-f 0≤g k-g 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    intro hs
    have H := ih (fun i hi => hs i (Nat.lt_succ_of_lt hi))
    have h := hs k (Nat.lt_succ_self k)
    linarith

end
end LinIsing.UISDC.Negative
