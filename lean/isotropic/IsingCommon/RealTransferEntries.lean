import IsingCommon.RealPhysicalTransfer

/-! Evaluate the two transfer sweeps in the ordinary configuration basis. -/
namespace LinIsing.UISDC.RealSpin.Spin
noncomputable section
open Matrix CAR Matching
open scoped Matrix BigOperators Classical
variable {n : ℕ}

def pairFactor (u v : ℂ) (σ τ : Row (Fin n)) (i : Fin n) := if σ i = τ i then u else v
def agreesOff (l : List (Fin n)) (σ τ : Row (Fin n)) := ∀ i,i ∉ l → σ i = τ i

theorem sweep_across (u v : ℂ) (l : List (Fin n)) (hl : l.Nodup) (σ τ : Row (Fin n)) :
    sweep l u v (across n).op σ τ =
      if agreesOff l σ τ then (l.map (pairFactor u v σ τ)).prod else 0 := by
  classical
  induction l generalizing σ with
  | nil =>
    have e : agreesOff [] σ τ ↔ σ = τ := by simp [agreesOff,funext_iff]
    simp [sweep,e,Matrix.one_apply]
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp hl
    let ρ := flip (fun j => decide (j=i)) σ
    have hρ (j : Fin n) (hj : j ≠ i) : ρ j = σ j := by simp [ρ,flip,hj]
    have e : agreesOff l σ τ ↔ agreesOff (i::l) σ τ ∧ σ i=τ i := by
      constructor
      · intro h
        exact ⟨fun j hj => h j (fun a => hj (List.mem_cons_of_mem _ a)),h i hi⟩
      · rintro ⟨h,a⟩ j hj
        by_cases e : j=i
        · exact e.symm ▸ a
        · exact h j (by simp [e,hj])
    have f : agreesOff l ρ τ ↔ agreesOff (i::l) σ τ ∧ σ i≠τ i := by
      have k : ρ i = τ i ↔ σ i ≠ τ i := by simp [ρ,flip]; cases σ i <;> cases τ i <;> decide
      constructor
      · intro h
        refine ⟨fun j hj => ?_,k.mp (h i hi)⟩
        have ne : j≠i := by rintro rfl; simp at hj
        rw [←hρ j ne]
        exact h j (fun a => hj (List.mem_cons_of_mem _ a))
      · rintro ⟨h,a⟩ j hj
        by_cases e : j=i
        · exact e.symm ▸ (k.mpr a)
        · rw [hρ j e]
          exact h j (by simp [e,hj])
    have g : l.map (pairFactor u v ρ τ) = l.map (pairFactor u v σ τ) := by
      apply List.map_congr_left
      intro j hj
      have ne : j ≠ i := by rintro rfl; exact hi hj
      simp [pairFactor,hρ j ne]
    change (boost u v ((across n).op i) * sweep l u v (across n).op) σ τ = _
    rw [across_op,boost,add_mul,smul_mul_assoc,smul_mul_assoc,one_mul,X,Xs,Matrix.add_apply,
      Matrix.smul_apply,Matrix.smul_apply,perm_mul]
    change u * sweep l u v (across n).op σ τ + v * sweep l u v (across n).op ρ τ = _
    rw [ih hl σ,ih hl ρ,g]
    by_cases a : agreesOff (i::l) σ τ <;> by_cases b : σ i = τ i <;>
      simp [e,f,a,b,pairFactor]

theorem across_entry (x : Boost) (σ τ : Row (Fin n)) :
    x.layer (across n) σ τ = ∏ i,pairFactor x.u x.v σ τ i := by
  have h : agreesOff (List.finRange n) σ τ := fun i hi => False.elim (hi (by simp))
  have e := sweep_across x.u x.v _ (List.nodup_finRange n) σ τ
  simpa only [h,ite_true,←List.ofFn_eq_map,List.prod_ofFn,Boost.layer,Matching.step] using e

def edgeValue (σ : Row (Fin n)) (i : Fin n) := spin (finRotate n i) σ * spin i σ

theorem sweep_along (u v : ℂ) (l : List (Fin n)) (A : Op (Row (Fin n))) (σ τ : Row (Fin n)) :
    (sweep l u v vertical * A) σ τ = (l.map fun i => u+v*edgeValue σ i).prod * A σ τ := by
  induction l with
  | nil => simp [sweep]
  | cons i l ih =>
    change (boost u v (vertical i) * sweep l u v vertical * A) σ τ = _
    rw [mul_assoc,boost,add_mul,smul_mul_assoc,smul_mul_assoc,one_mul,Matrix.add_apply,
      Matrix.smul_apply,Matrix.smul_apply,vertical,mul_assoc (Z _),Z,Z,Matrix.diagonal_mul,
      Matrix.diagonal_mul,ih,List.map_cons,List.prod_cons,edgeValue,smul_eq_mul,smul_eq_mul]
    ring

def sideValue (y : Boost) (σ : Row (Fin n)) := ∏ i,(y.u+y.v*edgeValue σ i)

theorem side_eq (y : Boost) (n : ℕ) : side y n = Matrix.diagonal (sideValue y) := by
  ext σ τ
  have e := sweep_along y.u y.v (List.finRange n) 1 σ τ
  rw [mul_one,Matrix.one_apply,←List.ofFn_eq_map,List.prod_ofFn] at e
  rw [side,e,Matrix.diagonal_apply]
  by_cases h : σ=τ <;> simp [sideValue,h]

theorem physical_entry (x y : Boost) (σ τ : Row (Fin n)) :
    physical x y n σ τ = sideValue y σ * (∏ i,pairFactor x.u x.v σ τ i) * sideValue y τ := by
  rw [physical,side_eq,Matrix.mul_diagonal,Matrix.diagonal_mul,across_entry]

end
end LinIsing.UISDC.RealSpin.Spin
