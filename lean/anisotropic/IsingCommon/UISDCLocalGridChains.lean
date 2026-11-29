import IsingCommon.UISDCLocalGridLoss

/-! The two orientations of the physical resonant grid. The estimate
compares the complete finite sum of adjacent logarithmic increments
between any retained index and its selected center. -/
namespace LinIsing.UISDC.Negative
noncomputable section
open Set Filter
open scoped Topology

theorem telescope_between (f g : ℕ→ℝ) {a b : ℕ} (hab : a≤b)
    (hs : ∀ i : ℕ, a ≤ i → i < b → f (i+1)-f i≤g (i+1)-g i) :
    f b-f a≤g b-g a := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hab
  have h := telescope_grid_loss (fun i => f (a+i)) (fun i => g (a+i)) k
  simp only [Nat.add_zero] at h
  apply h
  intro i hi
  simpa only [Nat.add_assoc] using hs (a+i) (by omega) (by omega)

theorem right_grid_chain (x f : ℕ→ℝ) (hx : StrictMono x) {a b : ℕ} (hab : a≤b)
    {c j C E : ℝ} (hj : 0<j) (ha : 0<x a) (hb : (x b)^2≤j)
    (hlog : 2*(Real.log 2+2+2*c)≤Real.log j) (hc : |realSlope c j (x a)|≤C)
    (hs : ∀ i : ℕ, a ≤ i → i < b → |(f (i+1)-f i)/(x (i+1)-x i)-realSlope c j ((x i+x (i+1))/2)|≤E) :
    f b-f a≤ -(Real.log j/4)*(x b-x a)^2+(C+E)*(x b-x a) := by
  let g := fun i => -(Real.log j/4)*(x i-x a)^2+(C+E)*(x i-x a)
  have h := telescope_between f g hab (by
    intro i hi hi'
    have hxnext := hx (Nat.lt_succ_self i)
    have hxi := hx.monotone hi
    have hn : x (i+1)≤x b := hx.monotone (by omega)
    have hq := right_midpoint_loss hj ha hxi hxnext
      ((pow_le_pow_left₀ ((ha.trans_le hxi).trans hxnext).le hn 2).trans hb)
      hlog hc (hs i hi hi')
    dsimp only [g]
    linear_combination hq)
  simpa only [g,sub_self,zero_pow (by decide : 2≠0),mul_zero,add_zero,sub_zero] using h

theorem left_grid_chain (x f : ℕ→ℝ) (hx : StrictMono x) {a b : ℕ} (hab : a≤b)
    {c j C E : ℝ} (hj : 0<j) (ha : 0<x a) (hb : (x b)^2≤j)
    (hlog : 2*(Real.log 2+2+2*c)≤Real.log j) (hc : |realSlope c j (x b)|≤C)
    (hs : ∀ i : ℕ, a ≤ i → i < b → |(f (i+1)-f i)/(x (i+1)-x i)-realSlope c j ((x i+x (i+1))/2)|≤E) :
    f a-f b≤ -(Real.log j/4)*(x a-x b)^2+(C+E)*(x b-x a) := by
  let g := fun i => (Real.log j/4)*(x i-x b)^2+(C+E)*(x i-x b)
  have h := telescope_between (fun i => -f i) g hab (by
    intro i hi hi'
    have hq := left_midpoint_loss hj (ha.trans_le (hx.monotone hi)) (hx (Nat.lt_succ_self i))
      (hx.monotone (by omega : i+1≤b)) hb hlog hc (hs i hi hi')
    dsimp only [g]
    linear_combination hq)
  dsimp only [g] at h
  simp only [sub_self,zero_pow (by decide : 2≠0),mul_zero,add_zero] at h
  linear_combination h

end
end LinIsing.UISDC.Negative
