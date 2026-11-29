import IsingCommon.UISDCRemovablePairs

/-! Appendix A.1, including the fixed block of divided pair factors. -/
noncomputable section
namespace LinIsing.UISDC.Cluster
open Set
open scoped BigOperators

def fixedDividedBlock (l k : ℕ) (P : Pairs (l+k)) (Q : Pairs l) : ℂ :=
  ManuscriptCauchy.unordered Q * (∏ j : Fin k,∏ i : Fin l,P (i.castAdd k) (j.natAdd l)) *
    ManuscriptCauchy.unordered (fun i j : Fin k => P (i.natAdd l) (j.natAdd l))

theorem continuous_divided_block (l k : ℕ) :
    Continuous (fun x : Pairs (l+k) × Pairs l => fixedDividedBlock l k x.1 x.2) := by
  unfold fixedDividedBlock ManuscriptCauchy.unordered
  fun_prop

/-- The divided expression agrees with the usual quotient wherever that
quotient is ordinary. Its multiplication identity continues to all
coincidences for which the extended internal quotients are given. -/
theorem divided_block_identity (l k : ℕ) (z : Fin l → ℂ) (P : Pairs (l+k)) (Q : Pairs l)
    (hQ : ∀ i j,i<j→P (i.castAdd k) (j.castAdd k)=(z i-z j)^2*Q i j) :
    ManuscriptCauchy.unordered P=ManuscriptCauchy.unordered (fun i j => (z i-z j)^2)*
      fixedDividedBlock l k P Q := by
  rw [unordered_block]
  rw [unordered_congr hQ]
  simp only [fixedDividedBlock,ManuscriptCauchy.unordered,Finset.prod_mul_distrib]
  ring

theorem divided_block_quotient (l k : ℕ) (z : Fin l → ℂ) (P : Pairs (l+k)) (Q : Pairs l)
    (hQ : ∀ i j,i<j→P (i.castAdd k) (j.castAdd k)=(z i-z j)^2*Q i j)
    (hz : ∀ i j,i<j → z i ≠ z j) :
    ManuscriptCauchy.unordered P/ManuscriptCauchy.unordered (fun i j => (z i-z j)^2)=
      fixedDividedBlock l k P Q := by
  have hn : ManuscriptCauchy.unordered (fun i j : Fin l => (z i-z j)^2)≠0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ => Finset.prod_ne_zero_iff.mpr fun i _ =>
      pow_ne_zero _ (sub_ne_zero.mpr (hz _ _ i.isLt))
  apply (div_eq_iff hn).mpr
  rw [divided_block_identity l k z P Q hQ,mul_comm]

private theorem internal_bound {l : ℕ} (Q : Pairs l) {U : ℝ} (hU : 1≤U)
    (hq : ∀ i j,i<j→‖Q i j‖≤U) : ‖ManuscriptCauchy.unordered Q‖≤(U^l)^l := by
  unfold ManuscriptCauchy.unordered
  simp only [norm_prod]
  have hj (j : Fin l) : (∏ i : Fin j.val,‖Q ⟨i.val,i.isLt.trans j.isLt⟩ j‖)≤ U^l := by
    apply le_trans _ (pow_le_pow_right₀ hU j.isLt.le)
    simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] using
      (Finset.prod_le_prod₀ (s:=(Finset.univ : Finset (Fin j.val))) (fun i _ => norm_nonneg (Q ⟨i.val,i.isLt.trans j.isLt⟩ j))
        (fun i _ => hq _ _ i.isLt))
  simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] using
    Finset.prod_le_prod₀ (s:=Finset.univ) (fun j _ => Finset.prod_nonneg (fun i _ => norm_nonneg (Q ⟨i.val,i.isLt.trans j.isLt⟩ j))) (fun j _ => hj j)

/-- All ranks and both undivided and divided estimates, with one
Gaussian exponent independent of the retained labels and their bound.
The algebraic hypotheses on the extended quotients suffice for the
inequality; holomorphic extensions give these values by continuity. -/
theorem manuscript_pair_estimate {M δ : ℝ} (hM : 0≤M) (hδ : 0<δ) :
    ∃ A>0,∃ κ>0,
      (∀ n : ℕ,∀ P∈allowedArray n M δ,‖ManuscriptCauchy.unordered P‖≤A^n*Real.exp (-κ*(n:ℝ)^2)) ∧
      (∀ l : ℕ,∀ U : ℝ,∃ C>0,∀ k : ℕ,∀ P∈allowedArray (l+k) M δ,∀ Q : Pairs l,
        (∀ i j,i<j→‖Q i j‖≤U) →
        ‖fixedDividedBlock l k P Q‖≤C^(l+k)*Real.exp (-κ*((l+k:ℕ):ℝ)^2)) := by
  obtain ⟨A,hA,κ,hκ,hall⟩ := complete_gaussian hM hδ
  refine ⟨A,hA,κ,hκ,hall,?_⟩
  intro l U
  let q := max 1 U
  let y := max 1 M
  let a := max 1 A
  have hq : 1≤q := le_max_left _ _
  have hy : 1≤y := le_max_left _ _
  have ha : 1≤a := le_max_left _ _
  let V := Real.exp (2*κ*(l:ℝ))
  let C := q^l*y^l*a*V
  have hC : 0<C := by
    dsimp only [C,V]
    positivity
  refine ⟨C,hC,?_⟩
  intro k P hP Q hQ
  let e : Fin k ↪ Fin (l+k) := ⟨Fin.natAdd l,fun i j h => Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))⟩
  have htail := hall k _ (subarray_allowed e hP)
  have hcross (j : Fin k) (i : Fin l) : ‖P (i.castAdd k) (j.natAdd l)‖≤y := by
    apply (allowed_bound hP _).trans (le_max_right _ _)
    intro he
    have h := congrArg Fin.val he
    change i.val=l+j.val at h
    omega
  have hrow (j : Fin k) : (∏ i : Fin l,‖P (i.castAdd k) (j.natAdd l)‖)≤y^l := by
    simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] using
      Finset.prod_le_prod₀ (s:=Finset.univ) (fun i _ => norm_nonneg _) (fun i _ => hcross j i)
  have hrow' := Finset.prod_le_prod₀ (s:=Finset.univ) (fun j _ => Finset.prod_nonneg (fun i _ => norm_nonneg (P (i.castAdd k) (j.natAdd l)))) (fun j _ => hrow j)
  rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin] at hrow'
  have hb := internal_bound Q hq (fun i j hij => (hQ i j hij).trans (le_max_right _ _))
  have hpowQ := hb.trans (pow_le_pow_right₀ (one_le_pow₀ hq) (Nat.le_add_right l k))
  have hpowY := hrow'.trans (pow_le_pow_right₀ (one_le_pow₀ hy) (Nat.le_add_left k l))
  have hap : A^k≤a^(l+k) := (pow_le_pow_left₀ hA.le (le_max_right _ _) _).trans
    (pow_le_pow_right₀ ha (Nat.le_add_left k l))
  have hep : Real.exp (-κ*(k:ℝ)^2)≤V^(l+k)*Real.exp (-κ*((l+k:ℕ):ℝ)^2) := by
    rw [show V^(l+k)=Real.exp (((l+k:ℕ):ℝ)*(2*κ*(l:ℝ))) by dsimp only [V];rw [Real.exp_nat_mul],←Real.exp_add]
    apply Real.exp_le_exp.mpr
    push_cast
    nlinarith [mul_nonneg hκ.le (sq_nonneg (l:ℝ))]
  have htail' := htail.trans (mul_le_mul hap hep (Real.exp_pos _).le (by positivity))
  unfold fixedDividedBlock
  simp only [norm_mul,norm_prod]
  calc
    _ ≤ ((q^l)^(l+k)*(y^l)^(l+k))*(a^(l+k)*(V^(l+k)*Real.exp (-κ*((l+k:ℕ):ℝ)^2))) :=
      mul_le_mul (mul_le_mul hpowQ hpowY (Finset.prod_nonneg (fun _ _ => Finset.prod_nonneg (fun _ _ => norm_nonneg _))) (by positivity))
        htail' (norm_nonneg _) (by positivity)
    _ = _ := by dsimp only [C];simp only [mul_pow];ring

end LinIsing.UISDC.Cluster
