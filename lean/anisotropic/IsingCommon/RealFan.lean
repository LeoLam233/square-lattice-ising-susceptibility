import IsingCommon.RealRefFourier

/-! Reflection-split notation for the two complete Fourier grids.
The periodic singletons 0 and π occur exactly once. -/
namespace LinIsing.UISDC.RealSpin.Curve
noncomputable section
open Spin
open scoped Real BigOperators

variable {m n : ℕ} [NeZero m] [NeZero n]

structure Fan (m n : ℕ) [NeZero m] [NeZero n] where
  e : Fin m ⊕ Fin m ≃ Fin n
  θ : Fin n → ℝ
  φ : Fin n → ℝ
  hp : ∀ i, phase (θ i)^n = 1
  ha : ∀ j, phase (φ j)^n = -1
  pi : Function.Injective (fun i => phase (θ i))
  ai : Function.Injective (fun j => phase (φ j))
  zero : θ (e (.inl 0)) = 0
  half : θ (e (.inr 0)) = π
  neg : ∀ i, i ≠ 0 → θ (e (.inr i)) = -θ (e (.inl i))
  anti : ∀ j, φ (e (.inr j)) = -φ (e (.inl j))

def splitEquiv (hn : n=m+m) : Fin m ⊕ Fin m ≃ Fin n :=
  finSumFinEquiv.trans (finCongr hn.symm)

omit [NeZero m] [NeZero n] in
theorem split_left (hn : n=m+m) (i : Fin m) :
    (splitEquiv hn (.inl i)).val = i.val := rfl

omit [NeZero m] [NeZero n] in
theorem split_right (hn : n=m+m) (i : Fin m) :
    (splitEquiv hn (.inr i)).val = m+i.val := rfl

omit [NeZero m] [NeZero n] in
theorem p_left (hn : n=m+m) (i : Fin m) :
    pAngle n (splitEquiv hn (.inl i)) = angle n 0 i.val := by
  unfold pAngle posIndex
  rw [split_left]
  split <;> [rfl;omega]

omit [NeZero n] in
theorem p_right (hn : n=m+m) (i : Fin m) (hi : i ≠ 0) :
    pAngle n (splitEquiv hn (.inr i)) = -pAngle n (splitEquiv hn (.inl i)) := by
  rw [p_left hn,pAngle,posIndex,split_right]
  have h : 0 < i.val := Nat.pos_of_ne_zero (fun e => hi (Fin.ext e))
  have e : (if 2*(m+i.val) ≤ n then ((m+i.val:ℕ):ℤ)
      else ((n/2:ℕ):ℤ) - ((m+i.val:ℕ):ℤ)) = -(i.val:ℤ) := by split <;> omega
  rw [e,angle,angle]
  push_cast
  ring

omit [NeZero m] [NeZero n] in
theorem a_pair (hn : n=m+m) (i : Fin m) :
    aAngle n (splitEquiv hn (.inr i)) = -aAngle n (splitEquiv hn (.inl i)) := by
  unfold aAngle antiIndex
  rw [split_left,split_right]
  have e : (if 2*(m+i.val) < n then ((m+i.val:ℕ):ℤ)
      else ((n/2:ℕ):ℤ) - 1 - ((m+i.val:ℕ):ℤ)) = -1-(i.val:ℤ) := by split <;> omega
  have a : 2*i.val<n := by omega
  rw [e]
  simp only [a,ite_true,angle,Int.cast_sub,Int.cast_neg,Int.cast_one,Int.cast_natCast]
  ring

def fan (hn : n=m+m) : Fan m n where
  e := splitEquiv hn
  θ := pAngle n
  φ := aAngle n
  hp := p_pow
  ha := a_pow
  pi := p_inj
  ai := a_inj ⟨m,hn⟩
  zero := by rw [p_left];simp [angle]
  half := by
    rw [pAngle,posIndex,split_right,Fin.val_zero,add_zero]
    have a : 2*m ≤ n := by omega
    have b : (m:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne m
    simp only [a,ite_true,angle,Int.cast_natCast,add_zero]
    rw [hn,Nat.cast_add,←two_mul]
    field_simp
  neg := p_right hn
  anti := a_pair hn

def halfBasis : Bool → ℝ → ℝ | true => s | false => c
def endSign : Bool → ℝ | true => -1 | false => 1
def endRad (x y : ℝ) : Bool → ℝ | true => top x y | false => bottom x y
def endFactor (x y : ℝ) (b : Bool) (θ : ℝ) := rad x y θ*U x y θ/pole (endRad x y b) (rad x y θ)
def mult (i : Fin m) : ℝ := if i = 0 then 1 else 2

namespace Fan
variable (u : Fan m n)
def l (i : Fin m) := u.e (.inl i)
def r (i : Fin m) := u.e (.inr i)
def X (b : Bool) (i : Fin m) := if b && decide (i=0) then π else u.θ (u.l i)
def Y (i : Fin m) := u.φ (u.l i)
def A (b : Bool) (i : Fin m) := Real.cos (u.X b i)
def B (i : Fin m) := Real.cos (u.Y i)

theorem X_E (i : Fin m) : u.X false i = u.θ (u.l i) := by simp [X]
theorem X_0 (b : Bool) : u.X b 0 = if b then π else 0 := by simp [X,l,u.zero]
theorem X_ne (b : Bool) {i : Fin m} (hi : i ≠ 0) :
    u.X b i = u.θ (u.l i) := by simp [X,hi]

theorem cos_l (i : Fin m) : Real.cos (u.θ (u.l i)) = u.A false i := by rw [A,X_E]
theorem cos_r (i : Fin m) : Real.cos (u.θ (u.r i)) = u.A true i := by
  by_cases e : i=0
  · subst i
    rw [r,u.half,A,X_0];rfl
  · rw [r,u.neg i e,Real.cos_neg,A,X_ne _ _ e];rfl

theorem pX (b : Bool) (i : Fin m) : phase (u.X b i)^n = 1 := by
  by_cases e : i=0
  · subst i
    cases b
    · rw [X_E];exact u.hp _
    · rw [X_0,show (if true then π else 0) = π from rfl,←u.half];exact u.hp _
  · rw [X_ne _ _ e];exact u.hp _

theorem AB (b : Bool) (i j : Fin m) : u.A b i ≠ u.B j :=
  cos_opposite (u.pX b i) (u.ha _)

theorem split_sum {R : Type*} [AddCommMonoid R] (a : Fin n → R) :
    ∑ j, a j = ∑ i, a (u.l i) + ∑ i, a (u.r i) := by
  rw [←Equiv.sum_comp u.e a,Fintype.sum_sum_type]
  rfl

theorem split_prod {R : Type*} [CommMonoid R] (a : Fin n → R) :
    ∏ j, a j = (∏ i, a (u.l i)) * ∏ i, a (u.r i) := by
  rw [←Equiv.prod_comp u.e a,Fintype.prod_sum_type]
  rfl

end Fan
end
end LinIsing.UISDC.RealSpin.Curve
