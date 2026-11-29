import IsingCommon.ManuscriptCauchy

/-! Normalizing the two-family cleared alternant at the original pole
v_N w_N = 1, by induction in N, as in both manuscripts. -/
noncomputable section
namespace LinIsing.ManuscriptCauchy
open scoped BigOperators

private theorem cleared_entry {n : ℕ} (v w : Fin n → ℂ) (i j : Fin n) :
    cleared v w i j=∏ k, if k≠j then 1-v i*w k else 1 := by
  change (∏ k ∈ Finset.univ.erase j, (1-v i*w k))=_
  rw [← Finset.prod_filter]
  congr 1
  ext k
  simp

private theorem vandermonde_if {n : ℕ} (v : Fin n → ℂ) :
    (Matrix.vandermonde v).det = ∏ i, ∏ j, if i<j then v j-v i else 1 := by
  rw [Matrix.det_vandermonde]
  apply Finset.prod_congr rfl
  intro i _
  rw [← Finset.prod_filter]
  congr 1
  ext j
  simp

theorem vandermonde_last {n : ℕ} (v : Fin (n+1) → ℂ) :
    (Matrix.vandermonde v).det=(Matrix.vandermonde (fun i : Fin n => v i.castSucc)).det*
      ∏ i : Fin n, (v (Fin.last n)-v i.castSucc) := by
  rw [vandermonde_if,vandermonde_if,Fin.prod_univ_castSucc]
  have hn (j : Fin (n+1)) : ¬ Fin.last n<j := not_lt.mpr (Fin.le_last j)
  simp only [hn,ite_false,Finset.prod_const_one,mul_one]
  rw [←Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [Fin.prod_univ_castSucc]
  simp only [Fin.castSucc_lt_castSucc_iff,Fin.castSucc_lt_last,ite_true]

/-- All entries of the last row except its last one vanish on v_N w_N=1.
The surviving minor contains the former cleared determinant after removal
of one factor from each row. This is the residue normalization. -/
theorem reciprocal_step {n : ℕ} (v w : Fin (n+1) → ℂ)
    (h : v (Fin.last n)*w (Fin.last n)=1) :
    (cleared v w).det=(cleared (fun i : Fin n => v i.castSucc) (fun j : Fin n => w j.castSucc)).det*
      (∏ j : Fin n, (1-v (Fin.last n)*w j.castSucc))*
      (∏ i : Fin n, (1-v i.castSucc*w (Fin.last n))) := by
  let l := Fin.last n
  have hoff (j : Fin (n+1)) (hj : j≠l) : cleared v w l j=0 := by
    rw [cleared_entry,Fin.prod_univ_castSucc]
    simp [l,h,hj.symm]
  have hcorner : cleared v w l l=∏ j : Fin n,(1-v l*w j.castSucc) := by
    rw [cleared_entry,Fin.prod_univ_castSucc]
    simp [l,Fin.castSucc_ne_last]
  let cut := cleared (fun i : Fin n => v i.castSucc) (fun j : Fin n => w j.castSucc)
  let factor := fun i : Fin n => 1-v i.castSucc*w l
  have hminor : (cleared v w).submatrix Fin.castSucc Fin.castSucc=Matrix.of (fun i j => factor i*cut i j) := by
    ext i j
    change cleared v w i.castSucc j.castSucc=factor i*cleared _ _ i j
    rw [cleared_entry,cleared_entry,Fin.prod_univ_castSucc]
    have hlast : Fin.last n≠j.castSucc := Ne.symm (Fin.castSucc_ne_last j)
    simp only [ne_eq,Fin.castSucc_inj,ite_eq_left hlast]
    exact mul_comm _ _
  have hdet := Matrix.det_succ_row (cleared v w) l
  rw [Finset.sum_eq_single l] at hdet
  · rw [hcorner] at hdet
    change (cleared v w).det=(-1:ℂ)^(l.val+l.val)*(∏ j : Fin n, (1-v l*w j.castSucc))*
      ((cleared v w).submatrix l.succAbove l.succAbove).det at hdet
    rw [(Even.add_self l.val).neg_one_pow,one_mul] at hdet
    change (cleared v w).det=(∏ j : Fin n,(1-v l*w j.castSucc))*
      ((cleared v w).submatrix (Fin.last n).succAbove (Fin.last n).succAbove).det at hdet
    rw [Fin.succAbove_last,hminor,Matrix.det_mul_column] at hdet
    dsimp only [factor,cut,l] at hdet
    rw [hdet]
    ring
  · intro j _ hj
    rw [hoff j hj,mul_zero,zero_mul]
  · simp

/-- The universal scalar is fixed one rank at a time by the reciprocal pole. -/
theorem cleared_formula (n : ℕ) (v w : Fin n → ℂ) :
    (cleared v w).det=(Matrix.vandermonde v).det*(Matrix.vandermonde w).det := by
  induction n with
  | zero => simp [Matrix.det_fin_zero]
  | succ n ih =>
    obtain ⟨c,hc⟩:=two_alternants (n+1)
    let a : Fin (n+1) → ℂ := fun i => (i.val:ℂ)+1
    let b := fun i => (a i)⁻¹
    have hna (i : Fin (n+1)) : a i≠0 := by dsimp [a]; exact_mod_cast (by omega : (i.val+1:ℕ)≠0)
    have hrec (i : Fin (n+1)) : a i*b i=1 := mul_inv_cancel₀ (hna i)
    have ha : Function.Injective a := by
      intro i j hj
      change (i.val:ℂ)+1=(j.val:ℂ)+1 at hj
      have he := add_right_cancel hj
      apply Fin.ext
      exact_mod_cast he
    have hb : Function.Injective b := inv_injective.comp ha
    let l := Fin.last n
    have hdisc (j : Fin n) : (1-a l*b j.castSucc)*(1-a j.castSucc*b l)=
        (a l-a j.castSucc)*(b l-b j.castSucc) := by
      linear_combination (a j.castSucc*b j.castSucc-1)*(hrec l)
    have hrecurrence := reciprocal_step a b (hrec l)
    rw [ih] at hrecurrence
    have hex : (cleared a b).det=(Matrix.vandermonde a).det*(Matrix.vandermonde b).det := by
      rw [hrecurrence,vandermonde_last a,vandermonde_last b]
      have hp := Finset.prod_congr (s₁:=Finset.univ) rfl (fun j _ => hdisc j)
      simp only [Finset.prod_mul_distrib] at hp
      linear_combination (Matrix.vandermonde (fun i : Fin n => a i.castSucc)).det*
        (Matrix.vandermonde (fun i : Fin n => b i.castSucc)).det*hp
    have hprod := mul_ne_zero (Matrix.det_vandermonde_ne_zero_iff.mpr ha) (Matrix.det_vandermonde_ne_zero_iff.mpr hb)
    have hn : c=1 := by
      have hh := (hc a b).symm.trans hex
      apply mul_right_cancel₀ hprod
      linear_combination hh
    rw [hc,hn,one_mul]

theorem two_family_cauchy {n : ℕ} (v w : Fin n → ℂ) (hg : ∀ i j, 1-v i*w j≠0) :
    (ordinary v w).det=((Matrix.vandermonde v).det*(Matrix.vandermonde w).det)/
      (∏ i,∏ j, (1-v i*w j)) := by
  have hn : (∏ i,∏ j, (1-v i*w j))≠0 := Finset.prod_ne_zero_iff.mpr fun i _ =>
    Finset.prod_ne_zero_iff.mpr fun j _ => hg i j
  rw [eq_div_iff hn,←cleared_formula n,cleared_from_ordinary v w hg,mul_comm]

end LinIsing.ManuscriptCauchy
