import TableValues

/-! Mathematical meaning of the full smoothing: ordinary centred arithmetic
means on the original U_m, and not weighted averages taken as an assumption. -/
namespace AppendixB.Semantics
noncomputable section
open Finset
set_option maxHeartbeats 1800000

theorem take_sum (l : List ℕ) (w : ℕ) (h : w≤l.length) :
    (l.take w).sum=∑ j ∈ range w, l[j]?.getD 0 := by
  induction l generalizing w with
  | nil => rw [List.length_nil] at h;simp [show w=0 by omega]
  | cons a l ih =>
    cases w with
    | zero => simp
    | succ w =>
      rw [List.take_succ_cons,List.sum_cons,ih w (by simpa using h),sum_range_succ']
      simp only [List.getElem?_cons_succ,List.getElem?_cons_zero,Option.getD_some,add_comm]

theorem windows_at (l : List ℕ) (w i : ℕ) (hw : 0<w) (h : i+w≤l.length) :
    (windows w l)[i]?.getD 0=∑ j ∈ range w,l[i+j]?.getD 0 := by
  induction l generalizing i with
  | nil => rw [List.length_nil] at h;omega
  | cons a l ih =>
    rw [windows,ite_eq_left (show w≤(a::l).length by omega)]
    cases i with
    | zero =>
      rw [List.getElem?_cons_zero,Option.getD_some,take_sum _ _ (by omega)]
      simp
    | succ i =>
      rw [List.getElem?_cons_succ,ih i (by rw [List.length_cons] at h;omega)]
      simp only [Nat.succ_add,List.getElem?_cons_succ]

theorem pad_zero (x : List ℕ) (w i j : ℕ) (hj : j<w) :
    (List.replicate (w-1) 0 ++ x ++ List.replicate (w-1) 0)[i+(w-1-j)]?.getD 0 =
      if j ≤ i then x[i-j]?.getD 0 else 0 := by
  simp only [List.getElem?_append,List.length_append,List.length_replicate,List.getElem?_replicate]
  by_cases h : j ≤ i
  · rw [ite_eq_left h]
    split
    · rw [ite_eq_right (show ¬ i+(w-1-j)<w-1 by omega),show i+(w-1-j)-(w-1)=i-j by omega]
    · rw [List.getElem?_eq_none (show x.length ≤ i-j by omega)]
      split <;> rfl
  · rw [ite_eq_right h,ite_eq_left (show i+(w-1-j)<w-1+x.length by omega),
      ite_eq_left (show i+(w-1-j)<w-1 by omega),ite_eq_left (show i+(w-1-j)<w-1 by omega)]
    rfl

theorem convolve_at (x : List ℕ) (w i : ℕ) (hw : 0<w) (hi : i<(convolve w x).length) :
    (convolve w x)[i]?.getD 0 = ∑ j ∈ range w,if j ≤ i then x[i-j]?.getD 0 else 0 := by
  unfold convolve at *
  rw [windows_length _ _ hw] at hi
  rw [windows_at _ _ _ hw (by omega),←sum_range_reflect _ w]
  exact sum_congr rfl fun j hj => pad_zero x w i j (mem_range.mp hj)

def act (x : List ℕ) (f : ℕ→ℂ) : ℂ :=
  ∑ i ∈ range x.length, ((x[i]?.getD 0:ℕ):ℂ)*f i

theorem act_shift (x : List ℕ) (w j : ℕ) (hj : j<w) (f : ℕ→ℂ) :
    (∑ i ∈ range (x.length+(w-1)),
      ((if j ≤ i then x[i-j]?.getD 0 else 0:ℕ):ℂ)*f i) = act x (fun i => f (i+j)) := by
  rw [show x.length+(w-1)=j+(x.length+(w-1-j)) by omega, sum_range_add]
  rw [sum_eq_zero (s:=range j) (fun i hi => by rw [ite_eq_right (not_le.mpr (mem_range.mp hi))];simp)]
  rw [zero_add,sum_range_add]
  have z : (∑ i ∈ range (w-1-j),
      ((if j≤j+(x.length+i) then x[j+(x.length+i)-j]?.getD 0 else 0:ℕ):ℂ)*
        f (j+(x.length+i)))=0 := by
    apply sum_eq_zero
    intro i _
    rw [Nat.add_sub_cancel_left,List.getElem?_eq_none (by omega)]
    simp
  rw [z,add_zero,act]
  apply sum_congr rfl
  intro i _
  rw [ite_eq_left (by omega : j≤j+i),Nat.add_sub_cancel_left,add_comm j i]

theorem act_convolve (x : List ℕ) (w : ℕ) (hw : 0<w) (f : ℕ→ℂ) :
    act (convolve w x) f = ∑ j ∈ range w, act x (fun i => f (i+j)) := by
  have hl : (convolve w x).length=x.length+(w-1) := by
    unfold convolve
    rw [windows_length _ _ hw,List.length_append,List.length_append,List.length_replicate]
    omega
  unfold act
  rw [hl]
  calc
    _ = ∑ i ∈ range (x.length+(w-1)), ∑ j ∈ range w,
        ((if j ≤ i then x[i-j]?.getD 0 else 0:ℕ):ℂ)*f i := by
      apply sum_congr rfl
      intro i hi
      rw [convolve_at x w i hw (by rw [hl];exact mem_range.mp hi),Nat.cast_sum,sum_mul]
    _ = _ := by
      rw [sum_comm]
      exact sum_congr rfl fun j hj => act_shift x w j (mem_range.mp hj) f

/-- Literal, iterated, centred averages. All applications below are away
from the beginning of the sequence and use odd widths. -/
def iterated (f : ℕ→ℂ) (w : ℕ) : ℕ → ℕ → ℂ
| 0, m => f m
| n+1, m => (∑ j ∈ range w, iterated f w n (m+(w-1)/2-j))/(w:ℂ)

theorem iterated_formula (f : ℕ→ℂ) {w : ℕ} (hw : 0<w) (ho : w-1=(w-1)/2*2)
    (n m : ℕ) (hm : n*((w-1)/2)≤m) :
    iterated f w n m =
      act (repeated w n) (fun i => f (m+n*((w-1)/2)-i))/(w:ℂ)^n := by
  induction n generalizing m with
  | zero => simp [iterated,repeated,act]
  | succ n ih =>
    rw [Nat.succ_mul] at hm
    rw [iterated,repeated,act_convolve _ _ hw,pow_succ,←div_div]
    congr 1
    rw [div_eq_mul_inv, sum_mul]
    apply sum_congr rfl
    intro j hj
    have hj' := mem_range.mp hj
    rw [ih _ (by omega),div_eq_mul_inv]
    congr 2
    funext i
    rw [Nat.succ_mul]
    congr 1
    omega

theorem average_eq {w m : ℕ} (hw : w∈[23,25,27]) (hm : 850≤m) (ts : List ℕ) :
    centered ts w m = iterated (U ts) w 42 m := by
  have hw' : w=23 ∨ w=25 ∨ w=27 := by simpa using hw
  have hw0 : 0<w := by omega
  have hl : (repeated w 42).length=1+42*(w-1) := by
    rw [←(literal_weights hw0 42).1,(literal_weights hw0 42).2]
  rw [iterated_formula _ hw0 (by omega) 42 _ (by omega),act,hl,centered,
    show 42*((w-1)/2)=21*(w-1) by omega]

end
end AppendixB.Semantics
