import IsingCommon.RealIsingSweep
import IsingCommon.RealFourierClifford
import Mathlib.Logic.Equiv.Fin.Rotate

/-! Every twisted transfer sweep acts by a 2×2 matrix on one mode. -/
namespace LinIsing.UISDC.RealSpin.Spin
noncomputable section
open Matrix CAR
open scoped Matrix BigOperators

def rotP (u v t a b : ℂ) := (u^2+v^2)*a - 2*u*v*t⁻¹*b
def rotQ (u v t a b : ℂ) := (u^2+v^2)*b - 2*u*v*t*a

namespace Matching
variable {n : ℕ} (m : Matching (Fin n)) {u v z t : ℂ}

theorem wave_eq (z a b : ℂ) : wave n z a b =
    ∑ i, (waveFun n z a (m.e i) • p (m.e i) + waveFun n z b i • q i) := by
  simp only [wave,lin,atom, Finset.sum_add_distrib]
  rw [Equiv.sum_comp m.e (fun i => waveFun n z a i • p i)]

theorem wave_step (hu : u^2-v^2=1) (ht : t ≠ 0)
    (h : ∀ i, m.s i * z^(m.e i).val = t * z^i.val) (a b : ℂ) :
    m.step (List.finRange n) u v * wave n z a b =
      wave n z (rotP u v t a b) (rotQ u v t a b) * m.step (List.finRange n) u v := by
  rw [m.wave_eq z a b,m.wave_eq z (rotP _ _ _ _ _) _, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  have e : z^(m.e i).val = m.s i * t * z^i.val := by
    rw [mul_assoc,← h,←mul_assoc,m.sq,one_mul]
  have f : z^i.val = t⁻¹ * m.s i * z^(m.e i).val := by
    rw [mul_assoc,h,←mul_assoc,inv_mul_cancel₀ ht,one_mul]
  have hp : waveFun n z a (m.e i)*(u^2+v^2) - waveFun n z b i*(2*u*v*m.s i) =
      waveFun n z (rotP u v t a b) (m.e i) := by
    unfold waveFun rotP
    rw [f]
    linear_combination -scale n * b * t⁻¹ * z^(m.e i).val * 2 * u * v * m.sq i
  have hq : waveFun n z b i*(u^2+v^2) - waveFun n z a (m.e i)*(2*u*v*m.s i) =
      waveFun n z (rotQ u v t a b) i := by
    unfold waveFun rotQ
    rw [e]
    linear_combination -scale n * a * t * z^i.val * 2 * u * v * m.sq i
  rw [mul_add,mul_smul_comm,mul_smul_comm,
    m.stepP hu (List.nodup_finRange n) i (by simp),
    m.stepQ hu (List.nodup_finRange n) i (by simp),
    ←smul_mul_assoc,←smul_mul_assoc,←add_mul]
  congr 1
  simp only [smul_sub,smul_smul]
  rw [←hp,←hq,sub_smul,sub_smul]
  abel

def across (n : ℕ) : Matching (Fin n) where
  e := Equiv.refl _
  s _ := -1
  sq _ := by simp
  real _ := by simp

structure Twist where
  sign : ℂ
  sq : sign * sign = 1
  real : star sign = sign

def anti : Twist := ⟨-1,by simp,by simp⟩
def periodic : Twist := ⟨1,by simp,by simp⟩

def along (n : ℕ) (τ : Twist) : Matching (Fin n) where
  e := finRotate n
  s i := if i.val+1=n then τ.sign else 1
  sq i := by split <;> simp [τ.sq]
  real i := by split <;> simp [τ.real]

theorem across_op (i : Fin n) : (across n).op i = X i := by
  change (-1:ℂ) • (p i * q i) = X i
  rw [pq_skew,neg_one_smul,neg_neg,q_p]

theorem along_phase (τ : Twist) (hz : z^n = τ.sign) (i : Fin n) :
    (along n τ).s i * z^((along n τ).e i).val = z * z^i.val := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    obtain ⟨i,hi⟩ := i
    change (if i+1=n+1 then τ.sign else 1) * z^(finRotate (n+1) ⟨i,hi⟩).val = z * z^i
    by_cases a : i < n
    · rw [finRotate_of_lt a]
      simp [show i ≠ n from a.ne, pow_succ,mul_comm]
    · have e : i=n := by omega
      subst i
      rw [finRotate_last']
      simp [← hz,pow_succ,mul_comm]

theorem along_inside (τ : Twist) (i : Fin n) (hi : i.val+1 ≠ n) :
    (along n τ).op i = Z (finRotate n i) * Z i := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    obtain ⟨i,h⟩ := i
    have a : i < n := by simp at hi; omega
    rw [op]
    simp only [along,show i+1 ≠ n+1 from hi,ite_false,one_smul,finRotate_of_lt a]
    apply p_q_next
    · intro j; simp [Fin.lt_def,Fin.le_def]
    · simp [Fin.lt_def]

theorem along_seam (τ : Twist) (i : Fin n) (hi : i.val+1 = n) :
    (along n τ).op i = (-τ.sign) • (allFlip * (Z (finRotate n i) * Z i)) := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    obtain ⟨i,h⟩ := i
    have a : i = n := by simpa using hi
    subst i
    rw [op]
    simp only [along,ite_true,finRotate_last',p_q_wrap (i:=(⟨n,h⟩ : Fin (n+1))) (j:=(⟨0,by omega⟩ : Fin (n+1)))
      (fun k => by simp [Fin.le_def]; omega) (fun k => by simp),smul_neg,neg_smul]

end Matching

end
end LinIsing.UISDC.RealSpin.Spin
