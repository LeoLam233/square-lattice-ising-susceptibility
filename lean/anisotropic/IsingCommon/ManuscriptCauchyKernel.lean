import IsingCommon.ManuscriptCauchyResidue

/-! Specialization of the normalized two-family Cauchy formula to the
physical entries 1+(v_i-v_j)/(1-v_i v_j). Every pair occurs exactly twice. -/
noncomputable section
namespace LinIsing.ManuscriptCauchy
open scoped BigOperators

def unordered {n : ℕ} (f : Fin n → Fin n → ℂ) : ℂ :=
  ∏ j : Fin n, ∏ i : Fin j.val, f ⟨i.val,i.isLt.trans j.isLt⟩ j

theorem unordered_last {n : ℕ} (f : Fin (n+1) → Fin (n+1) → ℂ) :
    unordered f=unordered (fun i j : Fin n => f i.castSucc j.castSucc)*
      ∏ i : Fin n, f i.castSucc (Fin.last n) := by
  unfold unordered
  rw [Fin.prod_univ_castSucc]
  rfl

theorem difference_product {n : ℕ} (v : Fin n → ℂ) :
    (Matrix.vandermonde v).det=unordered (fun i j => v j-v i) := by
  induction n with
  | zero => simp [Matrix.det_fin_zero,unordered]
  | succ n ih => rw [vandermonde_last,unordered_last,ih]

/-- Explicit decomposition of every ordered reciprocal pair into the
diagonal and both orientations of each unordered pair. -/
theorem rectangle_product {n : ℕ} (v : Fin n → ℂ) :
    (∏ i, ∏ j, (1-v i*v j))=(∏ i,(1-v i^2))*(unordered (fun i j => 1-v i*v j))^2 := by
  induction n with
  | zero => simp [unordered]
  | succ n ih =>
    let w : Fin n → ℂ := fun i => v i.castSucc
    let t := v (Fin.last n)
    have he : (∏ i,∏ j, (1-v i*v j))=
        ((∏ i,∏ j,(1-w i*w j))*(∏ i,(1-w i*t)))*((∏ j,(1-t*w j))*(1-t*t)) := by
      rw [Fin.prod_univ_castSucc]
      simp only [Fin.prod_univ_castSucc (fun j => 1-v (Fin.last n)*v j)]
      congr 1
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => Fin.prod_univ_castSucc _
    rw [he,ih,unordered_last,Fin.prod_univ_castSucc (fun i => 1-v i^2)]
    have hh : (∏ j,(1-t*w j))=∏ i,(1-w i*t) := by simp only [mul_comm t]
    rw [hh]
    dsimp only [w,t]
    ring

theorem kernel_cauchy {n : ℕ} (v : Fin n → ℂ) (hg : ∀ i j, 1-v i*v j≠0) :
    (Matrix.of (fun i j => 1+(v i-v j)/(1-v i*v j))).det =
      unordered (fun i j => ((v i-v j)/(1-v i*v j))^2) := by
  let d := ∏ i, (1-v i^2)
  let U := unordered (fun i j => 1-v i*v j)
  let R := ∏ i, ∏ j,(1-v i*v j)
  have hd : d≠0 := Finset.prod_ne_zero_iff.mpr fun i _ => by simpa only [pow_two] using hg i i
  have hU : U≠0 := Finset.prod_ne_zero_iff.mpr fun j _ => Finset.prod_ne_zero_iff.mpr fun i _ => hg _ _
  have hR : R=d*U^2 := rectangle_product v
  have hK : Matrix.of (fun i j => 1+(v i-v j)/(1-v i*v j))=
      Matrix.of (fun i j => (1+v i)*(Matrix.of (fun i j => (1-v j)*ordinary v v i j)) i j) := by
    ext i j
    change 1+(v i-v j)/(1-v i*v j)=(1+v i)*((1-v j)*(1-v i*v j)⁻¹)
    field_simp [hg i j]
    ring
  rw [hK,Matrix.det_mul_column,Matrix.det_mul_row,two_family_cauchy v v hg]
  have hdiag : (∏ i, (1+v i))*(∏ i,(1-v i))=d := by
    rw [←Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => by ring
  rw [←mul_assoc,hdiag]
  change d*(((Matrix.vandermonde v).det*(Matrix.vandermonde v).det)/R)=_
  rw [hR,difference_product]
  let P := unordered (fun i j => v j-v i)
  have hp : unordered (fun i j => ((v i-v j)/(1-v i*v j))^2)=P^2/U^2 := by
    have pair (i j : Fin n) : ((v i-v j)/(1-v i*v j))^2=((v j-v i)/(1-v i*v j))^2 := by
      rw [show v i-v j= -(v j-v i) by ring,neg_div,neg_sq]
    simp only [pair,P,U,unordered,← Finset.prod_pow,div_pow,Finset.prod_div_distrib]
  rw [hp]
  change d*(P*P/(d*U^2))=P^2/U^2
  field_simp [hd,hU]

end LinIsing.ManuscriptCauchy
