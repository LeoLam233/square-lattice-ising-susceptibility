import IsingCommon.RealPositiveEntries

/-! Finite trace identities with an arbitrary marked spin insertion.
All rows are retained, including the coincident-site case. -/
namespace LinIsing.UISDC.RealSpin.Spin
noncomputable section
open Matrix CAR
open scoped Matrix BigOperators
variable {n : ℕ} {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

def chain (A : Fin n → Op Ω) := (List.ofFn A).prod

omit [Fintype Ω] [DecidableEq Ω] in
theorem sum_rows (f : (Fin (n+1) → Ω) → ℂ) [Fintype Ω] :
    ∑ σ,f σ = ∑ a, ∑ σ : Fin n → Ω, f (Fin.cons a σ) := by
  rw [←Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => Ω)) f,Fintype.sum_prod_type]
  rfl

theorem open_chain (A : Fin n → Op Ω) (B : Op Ω) (a b : Ω) :
    (chain A * B) a b = ∑ σ : Fin n → Ω,
      (∏ i, A i (Fin.cons (α:=fun _ => Ω) a σ i.castSucc) (σ i)) * B (Fin.cons (α:=fun _ => Ω) a σ (Fin.last n)) b := by
  induction n generalizing a with
  | zero => simp [chain,Fin.last_zero]
  | succ n ih =>
    have e : chain A = A 0 * chain (fun i => A (Fin.succ i)) := by
      rw [chain,chain,List.ofFn_succ,List.prod_cons]
    rw [e,mul_assoc,Matrix.mul_apply,sum_rows]
    apply Finset.sum_congr rfl
    intro k _
    rw [ih,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro σ _
    rw [Fin.prod_univ_succ]
    have el : Fin.last (n+1) = (Fin.last n).succ := rfl
    simp only [el, Fin.castSucc_succ, Fin.castSucc_zero,Fin.cons_zero,Fin.cons_succ,mul_assoc]

theorem cycle_trace (A : Fin n → Op Ω) [NeZero n] :
    (chain A).trace = ∑ σ : Fin n → Ω, ∏ i, A i (σ i) (σ (finRotate n i)) := by
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n =>
    have e : chain A = chain (fun i => A (Fin.castSucc i)) * A (Fin.last n) := by
      rw [chain,chain,List.ofFn_succ',List.prod_concat]
    rw [e,Matrix.trace,sum_rows]
    apply Finset.sum_congr rfl
    intro a _
    rw [Matrix.diag_apply,open_chain]
    apply Finset.sum_congr rfl
    intro σ _
    have er (i : Fin n) : finRotate (n+1) i.castSucc = i.succ := finRotate_of_lt i.isLt
    rw [Fin.prod_univ_castSucc,finRotate_last,Fin.cons_zero]
    simp only [er, Fin.cons_succ]

theorem cycle_insert (A : Fin n → Op Ω) [NeZero n] (f : Ω → ℂ) :
    (Matrix.diagonal f * chain A).trace =
      ∑ σ : Fin n → Ω,f (σ 0) * ∏ i,A i (σ i) (σ (finRotate n i)) := by
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n =>
    have e : chain A = chain (fun i => A (Fin.castSucc i)) * A (Fin.last n) := by
      rw [chain,chain,List.ofFn_succ',List.prod_concat]
    rw [e,Matrix.trace,sum_rows]
    apply Finset.sum_congr rfl
    intro a _
    rw [Matrix.diag_apply,Matrix.diagonal_mul,open_chain,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro σ _
    have er (i : Fin n) : finRotate (n+1) i.castSucc = i.succ := finRotate_of_lt i.isLt
    rw [Fin.prod_univ_castSucc,finRotate_last,Fin.cons_zero]
    simp only [er, Fin.cons_succ]

theorem chain_const (T : Op Ω) (n : ℕ) : chain (fun _ : Fin n => T) = T^n := by
  induction n with
  | zero => simp [chain]
  | succ n ih =>
    unfold chain at *
    rw [List.ofFn_succ,List.prod_cons,pow_succ',ih]

def marked (T M : Op Ω) (j : Fin n) (k : Fin n) := if k=j then M*T else T

theorem marked_chain (T M : Op Ω) (j : Fin n) :
    chain (marked T M j) = T^j.val * M * T^(n-j.val) := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    have e : chain (marked T M j) =
        marked T M j 0 * chain (fun i => marked T M j i.succ) := by
      rw [chain,chain,List.ofFn_succ,List.prod_cons]
    rw [e]
    cases j using Fin.cases with
    | zero =>
      have g (i : Fin n) : marked T M (0 : Fin (n+1)) i.succ = T := by simp [marked]
      rw [funext g,chain_const]
      simp [marked,pow_succ',mul_assoc]
    | succ j =>
      have g (i : Fin n) : marked T M j.succ i.succ = marked T M j i := by simp [marked]
      rw [funext g,ih]
      simp [marked,pow_succ',mul_assoc,Ne.symm (Fin.succ_ne_zero j)]

theorem cycle_marked (T : Op Ω) (f g : Ω → ℂ) [NeZero n] (j : Fin n) :
    (Matrix.diagonal f * T^j.val * Matrix.diagonal g * T^(n-j.val)).trace =
      ∑ σ : Fin n → Ω, f (σ 0)*g (σ j) * ∏ i,T (σ i) (σ (finRotate n i)) := by
  rw [mul_assoc (Matrix.diagonal f * _),mul_assoc (Matrix.diagonal f),←mul_assoc (T^j.val),
    ←marked_chain,cycle_insert]
  apply Finset.sum_congr rfl
  intro σ _
  have e (i : Fin n) :
      marked T (Matrix.diagonal g) j i (σ i) (σ (finRotate n i)) =
      (if i=j then g (σ i) else 1) * T (σ i) (σ (finRotate n i)) := by
    by_cases h : i=j
    · subst i; simp [marked]
    · simp [marked,h]
  simp only [e,Finset.prod_mul_distrib]
  simp [mul_assoc]

end
end LinIsing.UISDC.RealSpin.Spin
