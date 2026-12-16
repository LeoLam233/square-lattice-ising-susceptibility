import IsingCommon.RealToggle

/-! Exact positive-dispersion spectral sum at every available width.
High temperature has precisely the odd subsets; low temperature has
the even subsets including the zero-particle vacuum. -/
namespace LinIsing.UISDC.RealSpin.Curve
noncomputable section
open Spin External RealPlane
open scoped BigOperators
variable {m n : ℕ} [NeZero m] [NeZero n] {q : Phase} {x y : ℝ}

theorem toggle_sum (U V : List (Fin n) → ℂ)
    (add : ∀ t,0 ∉ t → U t = V (0::t))
    (drop : ∀ t,0 ∉ t → U (0::t) = V t) :
    ∑ t ∈ lists n, (if Even t.length then U t else 0) =
      ∑ t ∈ lists n, (if Odd t.length then V t else 0) := by
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n =>
    have ht {t : List (Fin (n+1))} (h : t ∈ ((List.finRange n).map Fin.succ).sublists') :
        0 ∉ t := fun a => by
      have b := (List.mem_sublists'.mp h).subset a
      simp at b
    have nd := List.nodup_sublists'.mpr (List.nodup_finRange (n+1))
    rw [lists,List.sum_toFinset _ nd,List.sum_toFinset _ nd,List.finRange_succ,
      List.sublists'_cons,List.map_append,List.map_append,List.sum_append,List.sum_append,
      add_comm]
    congr 1
    · rw [List.map_map]
      congr 1
      apply List.map_congr_left
      intro t h
      simp only [Function.comp_apply,List.length_cons,Nat.even_add_one,Nat.not_even_iff_odd,
        drop _ (ht h)]
    · rw [List.map_map]
      congr 1
      apply List.map_congr_left
      intro t h
      simp only [Function.comp_apply,List.length_cons,Nat.odd_add_one,Nat.not_odd_iff_even,
        add _ (ht h)]

def parity (q : Phase) (n : ℕ) : Prop := match q with
  | .high => Odd n
  | .low => Even n

instance (q : Phase) (n : ℕ) : Decidable (parity q n) := by
  cases q <;> unfold parity <;> infer_instance

namespace Fan
variable (u : Fan m n)
def signedTerm (q : Phase) (x y : ℝ) (a k : ℕ) (t : List (Fin n)) : ℂ :=
  waveTerm (u.rp x y) u.θ (u.fs x y) a k t *
    ((realPrefix q (realP x y) * weightTerm (u.Ws x y) (u.Kp x y) (u.Rs x y) t:ℝ):ℂ)

def positiveTerm (q : Phase) (x y : ℝ) (a k : ℕ) (t : List (Fin n)) : ℂ :=
  waveTerm (u.rt x y) u.θ (u.ft x y) a k t *
    ((realPrefix q (realP x y) * weightTerm (u.Wt x y) (u.Kt x y) (u.Rt x y) t:ℝ):ℂ)

theorem signed_low (h : realPhase .low x y) (a k : ℕ) (t : List (Fin n)) :
    u.signedTerm .low x y a k t = u.positiveTerm .low x y a k t := by
  have e : u.rp x y = u.rt x y := funext fun _ => low_rad h _
  simp only [signedTerm,positiveTerm,fs,ft,Ws,Wt,Kp,Kt,Rs,Rt,e]

theorem correct_parity (h : realPhase q x y) (hz : u.z = 0) (a k : ℕ) :
    ∑ t ∈ lists n, (if Even t.length then u.signedTerm q x y a k t else 0) =
    ∑ t ∈ lists n, (if parity q t.length then u.positiveTerm q x y a k t else 0) := by
  cases q with
  | low => simp only [u.signed_low h,parity]
  | high =>
    apply toggle_sum
    · intro t ht
      rw [←hz] at ht ⊢
      rw [signedTerm,positiveTerm,u.wave_on h _ _ _ ht,u.weight_on h _ ht]
    · intro t ht
      rw [←hz] at ht ⊢
      rw [signedTerm,positiveTerm,u.wave_off h _ _ _ ht,u.weight_off h _ ht]

end Fan

theorem all_widths (h : realPhase q x y) (w a : ℕ) (b : ℤ) :
    (cylinderPair x y (a,b) w:ℂ) =
      ∑ t ∈ lists (len w), if parity q t.length then
        (evenFan w).positiveTerm q x y a (b:Side w).val t else 0 := by
  rw [cylinder_spectrum h,←(evenFan w).correct_parity h rfl]
  apply Finset.sum_congr rfl
  intro t _
  split
  · rw [FormFactor.weight,(evenFan w).W_eq h,(evenFan w).kernel_eq h,signedWave,
      lambda_ratio ((evenFan w).ra_pos h.1 y),Fan.signedTerm,waveTerm,weightTerm,Fan.Ws,
      Fan.Kp,Fan.fs,Fan.Rs]
    simp only [mul_assoc]
  · rfl

end
end LinIsing.UISDC.RealSpin.Curve
