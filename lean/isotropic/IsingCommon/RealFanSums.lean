import IsingCommon.RealFan

/-! Elementary half-grid summation with both singleton weights. -/
namespace LinIsing.UISDC.RealSpin.Curve
noncomputable section
open scoped BigOperators Real

theorem cos_collision {θ φ : ℝ} (h : Real.cos θ = Real.cos φ) :
    phase θ = phase φ ∨ phase θ = phase (-φ) := by
  have k := Real.sin_sq_add_cos_sq θ
  rw [h] at k
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ (show Real.sin θ ^ 2 = Real.sin φ ^ 2 by
    linarith [Real.sin_sq_add_cos_sq φ]) with a|a
  · exact Or.inl (by simp only [phase,h,a])
  · exact Or.inr (by simp only [phase,h,a,Real.cos_neg,Real.sin_neg])

theorem hb_neg (b : Bool) (θ : ℝ) :
    halfBasis b (-θ) ^ 2 = halfBasis b θ ^ 2 := by
  cases b <;> simp [halfBasis,s,c,neg_div]

theorem phase_neg_pi : phase (-π) = phase π := by simp [phase]
theorem s_zero : s 0 = 0 := by simp [s]
theorem s_pi : s π = 1 := Real.sin_pi_div_two
theorem c_zero : c 0 = 1 := by simp [c]
theorem c_pi : c π = 0 := Real.cos_pi_div_two
theorem halfBasis_sq (b : Bool) (θ : ℝ) :
    2 * halfBasis b θ ^ 2 = 1 + endSign b * Real.cos θ := by
  cases b
  · simpa [halfBasis,endSign] using c_sq θ
  · simpa [halfBasis,endSign,sub_eq_add_neg] using s_sq θ

namespace Fan
variable {m n : ℕ} [NeZero m] [NeZero n] (u : Fan m n)

theorem lr_ne (i j : Fin m) : u.l i ≠ u.r j := by
  intro e
  have t : (Sum.inl i:Fin m ⊕ Fin m) = Sum.inr j := u.e.injective e
  contradiction

theorem linj : Function.Injective u.l := fun _ _ e => Sum.inl.inj (u.e.injective e)
theorem rinj : Function.Injective u.r := fun _ _ e => Sum.inr.inj (u.e.injective e)

theorem lneg {i : Fin m} (h : i ≠ 0) : u.θ (u.r i) = -u.θ (u.l i) := u.neg i h
theorem rneg {i : Fin m} (h : i ≠ 0) : u.θ (u.l i) = -u.θ (u.r i) := by rw [u.lneg h,neg_neg]
theorem aneg (j : Fin m) : u.φ (u.r j) = -u.φ (u.l j) := u.anti j
theorem lzero : u.θ (u.l 0) = 0 := u.zero
theorem rzero : u.θ (u.r 0) = π := u.half

theorem ainj (b : Bool) : Function.Injective (u.A b) := by
  intro i j e
  cases b
  · rw [←u.cos_l,←u.cos_l] at e
    rcases cos_collision e with h|h
    · exact u.linj (u.pi h)
    by_cases eq : j=0
    · subst j;rw [u.lzero,neg_zero,←u.lzero] at h
      exact u.linj (u.pi h)
    · rw [←u.lneg eq] at h
      exact (u.lr_ne _ _ (u.pi h)).elim
  · rw [←u.cos_r,←u.cos_r] at e
    rcases cos_collision e with h|h
    · exact u.rinj (u.pi h)
    by_cases eq : j=0
    · subst j;rw [u.rzero,phase_neg_pi,←u.rzero] at h
      exact u.rinj (u.pi h)
    · rw [←u.rneg eq] at h
      exact (u.lr_ne _ _ (u.pi h).symm).elim

theorem binj : Function.Injective u.B := by
  intro i j e
  rw [B,B,Y,Y] at e
  rcases cos_collision e with h|h
  · exact u.linj (u.ai h)
  · rw [←u.aneg j] at h
    exact (u.lr_ne _ _ (u.ai h)).elim

theorem odd_sum (k : ℝ → ℝ) (hk : ∀ θ,k (-θ) = k θ) :
    ∑ i, s (u.θ i) * c (u.θ i) * k (u.θ i) = 0 := by
  rw [u.split_sum,←Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro i _
  by_cases e : i=0
  · subst i;simp [u.lzero,u.rzero,s_zero,c_pi]
  rw [u.lneg e,hk]
  simp [s,c,neg_div]

theorem side_sum (b : Bool) (k : ℝ → ℝ) (hk : ∀ θ,k (-θ) = k θ) :
    ∑ i, halfBasis b (u.θ i) ^ 2 * k (u.θ i) =
      ∑ i,mult i * halfBasis b (u.X b i) ^ 2 * k (u.X b i) := by
  rw [u.split_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases e : i=0
  · subst i
    cases b <;> simp [mult,u.lzero,u.rzero,X_0,halfBasis,s_zero,c_pi]
  rw [u.lneg e,hk,hb_neg,u.X_ne _ e]
  simp only [mult,e,ite_false];ring

theorem X_sum (k : ℝ → ℝ) (hk : ∀ θ,k (-θ) = k θ) :
    ∑ i, k (u.θ i) = ∑ i,k (u.X false i) + ∑ i,k (u.X true i) := by
  rw [u.split_sum]
  simp only [X_E]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  by_cases e : i=0
  · subst i;rw [u.rzero,X_0];rfl
  rw [u.lneg e,hk,X_ne _ _ e]

theorem X_prod (k : ℝ → ℝ) (hk : ∀ θ,k (-θ) = k θ) :
    ∏ i, k (u.θ i) = (∏ i,k (u.X false i)) * ∏ i,k (u.X true i) := by
  rw [u.split_prod]
  simp only [X_E]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  by_cases e : i=0
  · subst i;rw [u.rzero,X_0];rfl
  rw [u.lneg e,hk,X_ne _ _ e]

theorem Y_prod (k : ℝ → ℝ) (hk : ∀ θ,k (-θ) = k θ) :
    ∏ i, k (u.φ i) = (∏ i,k (u.Y i))^2 := by
  rw [u.split_prod,_root_.sq]
  simp only [u.aneg,hk,Y]

end Fan
end
end LinIsing.UISDC.RealSpin.Curve
