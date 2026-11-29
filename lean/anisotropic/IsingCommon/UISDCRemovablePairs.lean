import IsingCommon.UISDCCompletePair

/-! The usual and removable pair arrays. Indices are labels, so the
first ℓ labels can be replaced by their divided holomorphic values. -/
noncomputable section
namespace LinIsing.UISDC.Cluster
open Set
open scoped BigOperators Topology

abbrev Pairs (n : ℕ) := Fin n → Fin n → ℂ

def ordinaryArray (n : ℕ) (M δ : ℝ) : Set (Pairs n) :=
  {P | ∃ z u : Fin n → ℂ, (∀ i,‖u i‖≤M) ∧ (∀ i j,δ≤‖1-u i*u j‖) ∧
    (∀ i j,1-z i*z j≠0) ∧ (∀ i j,i≠j→‖P i j‖≤M) ∧
    (∀ i j,i≠j→ P i j=rootKernel (z i) (z j)*rootKernel (u i) (u j))}

def allowedArray (n : ℕ) (M δ : ℝ) : Set (Pairs n) := closure (ordinaryArray n M δ)

theorem unordered_congr {n : ℕ} {F G : Pairs n} (he : ∀ i j,i<j→F i j=G i j) :
    ManuscriptCauchy.unordered F=ManuscriptCauchy.unordered G := by
  unfold ManuscriptCauchy.unordered
  refine Finset.prod_congr rfl fun j _ => Finset.prod_congr rfl fun i _ => he _ _ i.isLt

theorem unordered_continuous (n : ℕ) : Continuous (ManuscriptCauchy.unordered (n:=n)) := by
  unfold ManuscriptCauchy.unordered
  fun_prop

theorem complete_gaussian {M δ : ℝ} (hM : 0≤M) (hδ : 0<δ) :
    ∃ A>0,∃ κ>0,∀ n : ℕ,∀ P∈allowedArray n M δ,
       ‖ManuscriptCauchy.unordered P‖≤A^n*Real.exp (-κ*(n:ℝ)^2) := by
  obtain ⟨A,hA,κ,hκ,hord⟩ := ordinary_complete_gaussian hM hδ
  refine ⟨A,hA,κ,hκ,?_⟩
  intro n
  apply closure_minimal _ (isClosed_le (unordered_continuous n).norm continuous_const)
  rintro P ⟨z,u,hu,hd,hz,hb,hP⟩
  change ‖ManuscriptCauchy.unordered P‖≤_
  rw [unordered_congr (fun i j h => hP i j (ne_of_lt h))]
  exact hord n z u hu hd hz (fun i j h => (hP i j h) ▸ hb i j h)

theorem allowed_bound {n : ℕ} {M δ : ℝ} {P : Pairs n} (hP : P∈allowedArray n M δ)
    {i j : Fin n} (hij : i≠j) : ‖P i j‖≤M := by
  apply (closure_minimal (t:={p : Pairs n | ‖p i j‖≤M}) _
    (isClosed_le (by fun_prop) continuous_const)) hP
  rintro p ⟨_,_,_,_,_,hb,_⟩
  exact hb i j hij

theorem subarray_allowed {n k : ℕ} (emb : Fin k ↪ Fin n) {M δ : ℝ} {P : Pairs n}
    (hP : P∈allowedArray n M δ) :
    (fun i j => P (emb i) (emb j))∈allowedArray k M δ := by
  let restr := fun p : Pairs n => fun i j => p (emb i) (emb j)
  have hc : Continuous restr := by dsimp [restr]; fun_prop
  have hm : MapsTo restr (ordinaryArray n M δ) (ordinaryArray k M δ) := by
    rintro p ⟨z,u,hu,hd,hz,hb,hp⟩
    exact ⟨z ∘ emb,u ∘ emb,fun i => hu _,fun i j => hd _ _,fun i j => hz _ _,
      fun i j h => hb _ _ (emb.injective.ne h),fun i j h => hp _ _ (emb.injective.ne h)⟩
  exact hm.closure hc hP

/-- Factor any pair product into the internal block, all ℓk cross
pairs and the unaffected complement. Positions of labels are literal. -/
theorem unordered_block (l k : ℕ) (P : Pairs (l+k)) :
    ManuscriptCauchy.unordered P=
      ManuscriptCauchy.unordered (fun i j : Fin l => P (i.castAdd k) (j.castAdd k))*
      (∏ j : Fin k, ∏ i : Fin l, P (i.castAdd k) (j.natAdd l))*
      ManuscriptCauchy.unordered (fun i j : Fin k => P (i.natAdd l) (j.natAdd l)) := by
  induction k with
  | zero =>
    simp [ManuscriptCauchy.unordered]
  | succ k ih =>
    rw [ManuscriptCauchy.unordered_last]
    erw [ih (fun i j => P i.castSucc j.castSucc)]
    erw [Fin.prod_univ_add (fun i : Fin (l+k) => P i.castSucc (Fin.last (l+k)))]
    rw [Fin.prod_univ_castSucc (fun j : Fin (k+1) => ∏ i : Fin l,P (i.castAdd (k+1)) (j.natAdd l))]
    rw [ManuscriptCauchy.unordered_last (fun i j : Fin (k+1) => P (i.natAdd l) (j.natAdd l))]
    have e₁ (i : Fin l) : (i.castAdd k).castSucc=i.castAdd (k+1) := rfl
    have e₂ (i : Fin k) : (i.natAdd l).castSucc=i.castSucc.natAdd l := rfl
    have e₃ : Fin.last (l+k)=(Fin.last k).natAdd l := rfl
    simp only [e₁,e₂,e₃]
    ring

end LinIsing.UISDC.Cluster
