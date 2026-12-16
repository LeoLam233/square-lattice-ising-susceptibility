import TableCoefficients

/-! Replacing the optimized running-sum implementation with the series
of literal window sums; all subtractions below are exact in ℕ. -/
namespace AppendixB.Semantics
set_option maxHeartbeats 1200000

def windows (w : ℕ) : List ℕ → List ℕ
| [] => []
| x::xs => if w≤(x::xs).length then ((x::xs).take w).sum :: windows w xs else []

theorem windows_short (w : ℕ) (xs : List ℕ) (h : xs.length<w) : windows w xs=[] := by
  cases xs with
  | nil => rfl
  | cons x xs => rw [windows,ite_eq_right (not_le.mpr h)]

theorem windows_length (w : ℕ) (xs : List ℕ) (hw : 0<w) :
    (windows w xs).length=xs.length+1-w := by
  induction xs with
  | nil => rw [windows,List.length_nil];omega
  | cons x xs ih =>
    rw [windows,List.length_cons]
    split
    · rw [List.length_cons,ih];omega
    · rw [List.length_nil];omega

theorem rolling (w : ℕ) (l : List ℕ) (hw : 0<w) (hl : w≤l.length) :
    (l.take w).sum :: slide (l.take w).sum l (l.drop w) = windows w l := by
  induction l with
  | nil => rw [List.length_nil] at hl;omega
  | cons x xs ih =>
    cases w with
    | zero => omega
    | succ k =>
      rw [windows,ite_eq_left hl,List.drop_succ_cons]
      congr 1
      by_cases h : k<xs.length
      · rw [List.drop_eq_getElem_cons h,slide]
        have hsum : ((x::xs).take (k+1)).sum+xs[k]-x=(xs.take (k+1)).sum := by
          rw [List.take_succ_cons,List.sum_cons,List.take_succ_eq_append_getElem h,
            List.sum_append,List.sum_singleton]
          omega
        rw [hsum]
        exact ih h
      · rw [List.drop_eq_nil_of_le (not_lt.mp h),windows_short _ _ (by omega)]
        rfl

def convolve (w : ℕ) (x : List ℕ) :=
  windows w (List.replicate (w-1) 0 ++ x ++ List.replicate (w-1) 0)

theorem literal_pass {w : ℕ} (hw : 0<w) {x : List ℕ} (hx : 0<x.length) :
    pass w x = convolve w x := by
  apply rolling _ _ hw
  simp only [List.length_append,List.length_replicate]
  omega

def repeated (w : ℕ) : ℕ → List ℕ
| 0 => [1]
| n+1 => convolve w (repeated w n)

theorem literal_weights {w : ℕ} (hw : 0<w) (n : ℕ) :
    weights w n=repeated w n ∧ (weights w n).length=1+n*(w-1) := by
  induction n with
  | zero => simp [weights,repeated]
  | succ n ih =>
    have h : 0<(weights w n).length := by rw [ih.2];omega
    rw [weights,literal_pass hw h,repeated]
    refine ⟨congrArg (convolve w) ih.1,?_⟩
    unfold convolve
    rw [windows_length _ _ hw,List.length_append,List.length_append,
      List.length_replicate,ih.2,Nat.succ_mul]
    omega

/-- No current centre touches the artificial padding, or an order ≤11. -/
theorem selected_support (w m : ℕ) (hw : w∈[23,25,27]) (hm : 850≤m) (hm' : m≤1450) :
    304≤m-21*(w-1) ∧ m+21*(w-1)≤1996 ∧
    (weights w 42).length=1+42*(w-1) ∧
    (2043-m-21*(w-1)) + (weights w 42).length ≤ 2043-11 := by
  have H : w=23 ∨ w=25 ∨ w=27 := by simpa using hw
  rw [(literal_weights (by omega : 0<w) 42).2]
  omega

end AppendixB.Semantics
