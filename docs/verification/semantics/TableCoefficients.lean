import AppB.Interpolation
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Meaning of the integer certificate for the empirical Appendix B table.
The data's provenance is not a premise of either physical theorem. -/
namespace AppendixB.Semantics
noncomputable section
open Finset
set_option maxHeartbeats 1200000

theorem choose_step (m i : ℕ) : m.choose i * (m-i)/(i+1) = m.choose (i+1) := by
  rw [←Nat.choose_succ_right_eq,Nat.mul_div_cancel _ (Nat.succ_pos _)]

def alternating (m : ℕ) : ℕ → List ℕ → ℤ
| _, [] => 0
| i, x::xs => ((m.choose i*(m-2*i)*x:ℕ):ℤ)-alternating m (i+1) xs

theorem check_iff (m t : ℕ) (u : List ℕ) (i p q : ℕ) :
    checkSum m t u i (m.choose i) p q = true ↔
    (p:ℤ)+alternating m i u=(q:ℤ)+(m:ℤ)*t := by
  match u with
  | [] =>
    simp only [checkSum, beq_iff_eq, alternating,add_zero]
    exact_mod_cast Iff.rfl
  | [x] =>
    simp only [checkSum,beq_iff_eq,alternating,sub_zero]
    exact_mod_cast Iff.rfl
  | x::y::l =>
    rw [checkSum,choose_step,show m-i-1=m-(i+1) by omega,choose_step,check_iff,
      alternating,alternating,show m-2*i-2=m-2*(i+1) by omega]
    push_cast
    constructor <;> intro h <;> linarith

theorem alternating_sum (m i : ℕ) (u : List ℕ) :
    alternating m i u = ∑ k ∈ range u.length, (-1:ℤ)^k *
      (((m.choose (i+k) * (m-2*(i+k)) * u[k]?.getD 0:ℕ):ℤ)) := by
  induction u generalizing i with
  | nil => simp [alternating]
  | cons x xs ih =>
    rw [List.length_cons,sum_range_succ',alternating,ih]
    simp only [List.getElem?_cons_succ,List.getElem?_cons_zero,Option.getD_some,
      pow_zero,one_mul,add_zero,pow_succ,mul_neg_one,neg_mul,sum_neg_distrib]
    rw [sub_eq_add_neg,add_comm ((m.choose i*(m-2*i)*x:ℕ):ℤ)]
    congr 2
    apply sum_congr rfl
    intro k _
    rw [show i+(k+1)=i+1+k by omega]

theorem coefficient (m t : ℕ) (u : List ℕ) :
    checkSum m t u 0 1 0 0 = true ↔
    (m:ℤ)*t=∑ i ∈ range u.length,(-1:ℤ)^i*(((m.choose i*(m-2*i)*u[i]?.getD 0:ℕ):ℤ)) := by
  simpa only [Nat.choose_zero_right, Nat.cast_zero,zero_add,alternating_sum] using
    (check_iff m t u 0 0 0).trans eq_comm

/-- The input lists hold indices n,n−2,... and n−1,n−3,... in that order. -/
def source (n : ℕ) (u v : List ℕ) (m : ℕ) : ℕ :=
  if (n-m)%2=0 then u[(n-m)/2]?.getD 0 else v[(n-m)/2]?.getD 0

theorem source_step {n m : ℕ} (h : m≤n) (a : ℕ) (u v : List ℕ) :
    source (n+1) (a::u) v m=source n v u m := by
  unfold source
  by_cases h' : (n-m)%2=0
  · rw [ite_eq_left h',ite_eq_right (by omega : (n+1-m)%2≠0),
      show (n+1-m)/2=(n-m)/2 by omega]
  · rw [ite_eq_right h',ite_eq_left (by omega : (n+1-m)%2=0),
      show (n+1-m)/2=(n-m)/2+1 by omega,List.getElem?_cons_succ]

theorem lengths {n : ℕ} {u v t : List ℕ} (h : transform n u v t) :
    u.length=(n+1)/2 ∧ v.length=n/2 ∧ t.length=n := by
  induction t generalizing n u v with
  | nil =>
    rw [transform] at h
    obtain ⟨rfl,rfl,rfl⟩:=h
    decide
  | cons b bs ih =>
    rw [transform] at h
    obtain ⟨hn,hu,_,ht⟩:=h
    obtain ⟨_,_,_⟩ := ih ht
    rw [List.length_cons]
    simp only [List.length_tail] at *
    omega

/-- Every order, without replacing the coefficient extraction by a floating
point calculation. The upper summation bound is precisely 2i<m. -/
def transformed (n : ℕ) (u v t : List ℕ) : Prop :=
  t.length=n ∧ ∀ m : ℕ, 0<m → m≤n →
    (m:ℤ)*(t[n-m]?.getD 0:ℕ)=∑ i ∈ range ((m+1)/2), (-1:ℤ)^i *
      (((m.choose i*(m-2*i)*source n u v (m-2*i)):ℕ):ℤ)

theorem transformed_of_check {n : ℕ} {u v t : List ℕ} (h : transform n u v t) :
    transformed n u v t := by
  refine ⟨(lengths h).2.2,?_⟩
  induction t generalizing n u v with
  | nil => have hz := (lengths h).2.2;rw [List.length_nil] at hz;omega
  | cons b bs ih =>
    have hu := (lengths h).1
    cases n with
    | zero => omega
    | succ n =>
      cases u with
      | nil => rw [List.length_nil] at hu;omega
      | cons a u =>
        rw [transform] at h
        obtain ⟨_,_,hc,ht⟩:=h
        change transform n v u bs at ht
        intro m hm hm'
        rcases eq_or_lt_of_le hm' with rfl|hml
        · rw [Nat.sub_self,List.getElem?_cons_zero,Option.getD_some]
          refine ((coefficient _ _ _).mp hc).trans ?_
          rw [hu]
          apply sum_congr rfl
          intro i hi
          simp only [mem_range] at hi
          rw [source,show n+1-(n+1-2*i)=2*i by omega,ite_eq_left (by omega : (2*i)%2=0),
            show (2*i)/2=i by omega]
        · have hl : m≤n := by omega
          rw [show n+1-m=(n-m)+1 by omega,List.getElem?_cons_succ]
          refine (ih ht m hm hl).trans ?_
          apply sum_congr rfl
          intro i _
          rw [source_step (show m-2*i≤n by omega)]
end
end AppendixB.Semantics
