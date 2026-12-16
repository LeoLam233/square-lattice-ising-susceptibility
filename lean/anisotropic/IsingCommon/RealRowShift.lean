import IsingCommon.RealSweepWave

/-! Ordinary translation on the spin configuration basis and its boundary
defect on the two Jordan–Wigner strings. -/
namespace LinIsing.UISDC.RealSpin.Spin
noncomputable section
open Matrix CAR Matching
open scoped Matrix
variable {ι : Type*} [Fintype ι] [LinearOrder ι]

def shift (e : ι ≃ ι) : Op (Row ι) := perm (fun σ i => σ (e i))

theorem shift_inv (e : ι ≃ ι) : shift e * shift e.symm = 1 := by
  apply perm_inv
  intro σ
  funext i
  exact congrArg σ (e.apply_symm_apply _)

theorem shift_Z (e : ι ≃ ι) (i : ι) : shift e * Z i = Z (e i) * shift e := by
  ext σ τ
  rw [shift,perm_mul,Z,Matrix.diagonal_apply,Z,Matrix.diagonal_mul]
  simp [perm,spin]

theorem shift_Xs (e : ι ≃ ι) (u v : Row ι) (h : ∀ i,v (e i) = u i) :
    shift e * Xs u = Xs v * shift e := by
  rw [shift,Xs,Xs,perm_comp,perm_comp]
  congr 1
  funext σ i
  simp only [flip,h]

theorem shift_parity (e : ι ≃ ι) : shift e * allFlip = allFlip * shift e :=
  shift_Xs e _ _ (fun _ => rfl)

theorem X_string (k j : ι) (u : Row ι) :
    X k * (Xs u * Z j) = if j=k then -(Xs u * Z j * X k) else Xs u * Z j * X k := by
  rw [X,←mul_assoc,Xs_comm,mul_assoc,mul_assoc (Xs u) (Z j),Z_Xs]
  by_cases h : j=k <;> simp [h]

variable {n : ℕ} [NeZero n]

def seam (i : Fin n) : Op (Row (Fin n)) := if finRotate n i = 0 then allFlip else 1

theorem rotate_cases (i : Fin n) :
    ((finRotate n i).val = i.val+1 ∧ finRotate n i ≠ 0) ∨
      (i.val+1=n ∧ finRotate n i = 0) := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    obtain ⟨i,hi⟩ := i
    by_cases h : i < n
    · left
      rw [finRotate_of_lt h]
      simp
    · have e : i=n := by omega
      subst i
      exact Or.inr ⟨rfl,finRotate_last'⟩

theorem strings_under_shift (f : Fin n → Row (Fin n))
    (hf : ∀ i j,f i j = decide (j < i) ∨ f i j = decide (j ≤ i))
    (hu : ∀ i j,i ≠ j → f i j = decide (j < i))
    (hd : ∀ i j, f i i = f j j) (i : Fin n) :
    shift (finRotate n) * Xs (f i) = X 0 * seam i * Xs (f (finRotate n i)) * shift (finRotate n) := by
  have hu' (k j : Fin n) (h : j < k) : f k j = true := by
    rcases hf k j with e|e <;> simp [e,h,h.le]
  have hl (k j : Fin n) (h : k < j) : f k j = false := by
    rw [hu k j h.ne]
    simp [h.not_gt]
  rcases rotate_cases i with ⟨ai,bi⟩|⟨ai,bi⟩
  · rw [seam,ite_eq_right_iff.mpr (fun e => (bi e).elim),mul_one,X,Xs_xor]
    apply shift_Xs
    intro j
    rw [flip]
    by_cases e : i=j
    · subst j
      rw [decide_eq_false bi,Bool.false_xor,hd (finRotate n i) i]
    rcases rotate_cases j with ⟨aj,bj⟩|⟨aj,bj⟩
    · simp only [bj,decide_false,Bool.false_xor]
      rw [hu i j e,hu _ _ ((finRotate n).injective.ne e)]
      simp only [Fin.lt_def,ai,aj,Nat.succ_lt_succ_iff]
    · rw [bj,hu' _ _ (show (0:Fin n) < finRotate n i by rw [Fin.lt_def,ai]; exact Nat.zero_lt_succ _),
        hl _ _ (show i < j by rw [Fin.lt_def]; have := Fin.val_ne_of_ne e; omega)]
      simp
  · simp only [seam,bi,ite_true,X,allFlip,Xs_xor]
    apply shift_Xs
    intro j
    simp only [flip]
    by_cases e : i=j
    · subst j
      simp [bi,hd 0 i]
    have bj : finRotate n j ≠ 0 := by rw [←bi]; exact (finRotate n).injective.ne (Ne.symm e)
    have aj : j < i := by rw [Fin.lt_def]; have := Fin.val_ne_of_ne e; omega
    rw [hu' _ _ aj,hl _ _ (lt_of_le_of_ne (show (0:Fin n) ≤ finRotate n j from Nat.zero_le _) (Ne.symm bj)),decide_eq_false bj]
    rfl

theorem shift_p (i : Fin n) :
    shift (finRotate n) * p i =
      X 0 * seam i * p (finRotate n i) * shift (finRotate n) := by
  rw [p,←mul_assoc,strings_under_shift before (fun _ _ => Or.inl rfl) (fun _ _ _ => rfl)
    (by simp [before]),mul_assoc,shift_Z,p]
  simp only [mul_assoc]

theorem shift_q (i : Fin n) :
    shift (finRotate n) * q i =
      X 0 * seam i * q (finRotate n i) * shift (finRotate n) := by
  rw [q,←mul_assoc,strings_under_shift through (fun _ _ => Or.inr rfl)
    (fun i j e => by simp [through,le_iff_lt_or_eq,Ne.symm e]) (by simp [through]),
    mul_assoc,shift_Z,q]
  simp only [mul_assoc]

end
end LinIsing.UISDC.RealSpin.Spin
