import TableWindows
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp

/-! The integer-pair computation, interpreted in the original complex normalization. -/
namespace AppendixB.Semantics
noncomputable section
open Finset Complex
set_option maxHeartbeats 1800000
set_option maxRecDepth 10000

def read (v : Pair) : ℂ := (v.1:ℂ)+(v.2:ℂ)*(Real.sqrt 15:ℂ)*I
def α : ℂ := -1-(Real.sqrt 15:ℂ)*I
def star : ℂ := (-1-(Real.sqrt 15:ℂ)*I)/4

theorem read_zero : read (0,0)=0 := by simp [read]
theorem read_one : read (1,0)=1 := by simp [read]
theorem read_add (x y : Pair) : read (add x y)=read x+read y := by
  simp only [read,add,Int.cast_add]
  ring
theorem read_scale (x : ℤ) (v : Pair) : read (scale x v)=(x:ℂ)*read v := by
  simp only [read,scale,Int.cast_mul]
  ring
theorem read_twist (v : Pair) : read (twist v)=α*read v := by
  have h : (Real.sqrt 15:ℂ)^2=15 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ)≤15)
  simp only [read,twist,α,Int.cast_add,Int.cast_neg,Int.cast_sub,Int.cast_mul,Int.cast_ofNat]
  ring_nf
  rw [h,I_sq]
  ring

theorem falling_exact (m : ℕ) :
    falling m * Nat.factorial 11 = m.descFactorial 12 := by
  have e : falling m=m.descFactorial 12/Nat.factorial 11 := by
    change _=m.descFactorial 12/39916800
    unfold falling
    congr 1
    norm_num [Nat.descFactorial]
    ring
  rw [e,Nat.descFactorial_eq_factorial_mul_choose,
    show Nat.factorial 12=12*Nat.factorial 11 from rfl]
  apply Nat.div_mul_cancel
  exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _

theorem powers (m : ℕ) (ts : List ℕ) (hl : ts.length=m) :
    read (samples m ts).1=α^m := by
  induction ts generalizing m with
  | nil => subst m;exact read_one.trans (pow_zero _).symm
  | cons t ts ih =>
    subst m
    rw [List.length_cons,samples,read_twist,ih _ (by simp),pow_succ',Nat.add_sub_cancel]
    
theorem values (m : ℕ) (ts : List ℕ) (hl : ts.length=m) (i : ℕ) (hi : i<m) :
    read (((samples m ts).2[i]?).getD (0,0)) =
      (ts[i]?.getD 0:ℕ)*(falling (m-i):ℂ)*(8:ℂ)^(2043-(m-i))*α^(m-i) := by
  induction ts generalizing m i with
  | nil => simp at hl;omega
  | cons t ts ih =>
    subst m
    rw [List.length_cons,samples]
    cases i with
    | zero =>
      rw [List.getElem?_cons_zero,List.getElem?_cons_zero,Option.getD_some,Option.getD_some,
        read_scale,read_twist,powers _ ts (by simp)]
      rw [show ((Int.ofNat (t*falling (ts.length+1)*8^(2043-(ts.length+1))):ℤ):ℂ) =
        ((t*falling (ts.length+1)*8^(2043-(ts.length+1)):ℕ):ℂ) by norm_cast]
      simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,
        tsub_zero,Nat.add_sub_cancel,pow_succ' α]
    | succ i =>
      rw [List.getElem?_cons_succ,List.getElem?_cons_succ,Nat.add_sub_cancel,Nat.succ_sub_succ_eq_sub]
      rw [List.length_cons] at hi
      exact ih ts.length rfl i (by omega)

/-- U_m for b_m=t_m/2^m. Index zero, which does not occur at any selected
centre, can be assigned the default value without affecting the formula. -/
def U (ts : List ℕ) (m : ℕ) : ℂ :=
  ((ts[2043-m]?.getD 0:ℕ):ℂ)/2^m * star^m * (m.descFactorial 12:ℂ)/(Nat.factorial 11:ℂ)

theorem values_original (ts : List ℕ) (h : ts.length=2043) (j : ℕ) (hj : j<2043) :
    read (((samples 2043 ts).2[j]?).getD (0,0)) =
      (8:ℂ)^2043 * U ts (2043-j) := by
  let m := 2043-j
  have hm : m≤2043 := Nat.sub_le _ _
  rw [values _ ts h j hj,U,show 2043-(2043-j)=j by omega,←falling_exact]
  have h1 : (8:ℂ)^2043=8^j*8^m := by rw [←pow_add,show j+m=2043 by omega]
  have h2 : (8:ℂ)^m=2^m*4^m := by rw [←mul_pow];norm_num
  change _=(8:ℂ)^2043 * ((((ts[j]?.getD 0:ℕ):ℂ)/2^m) * (α/4)^m *
    ((falling m*Nat.factorial 11:ℕ):ℂ)/(Nat.factorial 11:ℂ))
  rw [h1,h2,div_pow,Nat.cast_mul]
  have hne : (Nat.factorial 11:ℂ)≠0 := by exact_mod_cast (Nat.factorial_pos 11).ne'
  field_simp
  ring

theorem read_length (m : ℕ) (ts : List ℕ) : (samples m ts).2.length=ts.length := by
  induction ts generalizing m with
  | nil => rfl
  | cons x xs ih => rw [samples];simp only [List.length_cons,ih]

theorem read_dot (ws : List ℕ) (ys : List Pair) (h : ws.length≤ys.length) :
    read (dot ws ys) = ∑ i ∈ range ws.length, ((ws[i]?.getD 0:ℕ):ℂ)*
      read (ys[i]?.getD (0,0)) := by
  induction ws generalizing ys with
  | nil => cases ys <;> simp [dot,read_zero]
  | cons a as ih =>
    cases ys with
    | nil => simp at h
    | cons b bs =>
      rw [dot,read_add,read_scale,ih bs (by simpa using h),List.length_cons,
        sum_range_succ',add_comm]
      simp only [List.getElem?_cons_succ,List.getElem?_cons_zero,Option.getD_some]
      norm_cast

def centered (ts : List ℕ) (w m : ℕ) : ℂ :=
  (∑ i ∈ range (1+42*(w-1)), ((repeated w 42)[i]?.getD 0:ℕ)*U ts (m+21*(w-1)-i))/(w:ℂ)^42

theorem centered_eq {ts : List ℕ} (ht : ts.length=2043) {w m : ℕ} (hw : w∈[23,25,27])
    (hm : 850≤m) (hm' : m≤1450) :
    read (smoothed ts w m) = (8:ℂ)^2043 * (w:ℂ)^42 * centered ts w m := by
  obtain ⟨_,_,hlen,hnum⟩:=selected_support w m hw hm hm'
  have hw' : w=23 ∨ w=25 ∨ w=27 := by simpa using hw
  have hw0 : 0<w := by omega
  have hwℂ : (w:ℂ)≠0 := by exact_mod_cast hw0.ne'
  have hl : (weights w 42).length≤
      ((samples 2043 ts).2.drop (2043-m-21*(w-1))).length := by
    rw [List.length_drop,read_length,ht];omega
  rw [smoothed,read_dot _ _ hl,hlen,(literal_weights hw0 42).1,centered,mul_assoc,
    mul_div_cancel₀ _ (pow_ne_zero 42 hwℂ),mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [mem_range] at hi
  rw [List.getElem?_drop,values_original ts ht _ (by omega),
    show 2043-(2043-m-21*(w-1)+i)=m+21*(w-1)-i by omega]
  exact mul_left_comm _ _ _

end
end AppendixB.Semantics
