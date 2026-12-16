import IsingCommon.RealVacuumCharacter

/-! Reference vectors for both charge sectors. They are used only to
calculate the discrete parity and translation characters. -/
namespace LinIsing.UISDC.RealSpin.Spin
noncomputable section
open Matrix CAR Matching
open scoped Matrix BigOperators

variable {ι : Type*} [Fintype ι] [LinearOrder ι]
def uniform (ι : Type*) : Op (Row ι) := Matrix.of fun _ _ => 1
def same (b : Bool) (ι : Type*) [Fintype ι] : Op (Row ι) :=
  Matrix.of fun σ _ => if σ = (fun _ => b) then 1 else 0
def cat (ι : Type*) [Fintype ι] : Op (Row ι) := same true ι - same false ι

omit [Fintype ι] [LinearOrder ι] in
theorem uniform_ne : uniform ι ≠ 0 := by
  intro h
  have a := congrArg (fun (A : Op (Row ι)) => A (fun _ => true) (fun _ => true)) h
  exact one_ne_zero (α:=ℂ) a

theorem uniform_perm (f : Row ι → Row ι) : perm f * uniform ι = uniform ι := by
  ext i j
  rw [perm_mul]
  rfl

theorem uniform_pq (i : ι) : p i * uniform ι = -(q i * uniform ι) := by
  have h : X i * uniform ι = uniform ι := uniform_perm _
  conv => lhs; rhs; rw [←h]
  rw [←q_p,←mul_assoc,←mul_assoc,pq_skew,neg_mul,mul_assoc,p_sq,mul_one,neg_mul]

omit [LinearOrder ι] in
theorem cat_ne [Nonempty ι] : cat ι ≠ 0 := by
  intro h
  have a := congrArg (fun (A : Op (Row ι)) => A (fun _ => true) (fun _ => true)) h
  obtain ⟨i⟩ := ‹Nonempty ι›
  have b : (fun _ : ι => true) ≠ (fun _ => false) := by
    intro e
    exact (by decide : true ≠ false) (congrFun e i)
  simp [cat,same,b] at a

theorem shift_same (e : ι ≃ ι) (b : Bool) : shift e * same b ι = same b ι := by
  ext σ τ
  have h : (fun i => σ (e i)) = (fun _ => b) ↔ σ = (fun _ => b) := by
    constructor
    · intro a
      funext i
      simpa using congrFun a (e.symm i)
    · intro a
      rw [a]
  rw [shift,perm_mul]
  simp only [same,Matrix.of_apply,h]

theorem flip_same (b : Bool) : allFlip * same b ι = same (!b) ι := by
  ext σ τ
  have h : flip (fun _ => true) σ = (fun _ => b) ↔ σ = (fun _ => !b) := by
    constructor
    · intro a
      funext i
      have e := congrFun a i
      cases b <;> cases t : σ i <;> simp [flip,t] at e ⊢
    · intro a
      rw [a]
      funext i
      simp [flip]
  rw [allFlip,Xs,perm_mul]
  simp only [same,Matrix.of_apply,h]

theorem flip_cat : allFlip * cat ι = -cat ι := by
  rw [cat,mul_sub,flip_same,flip_same,neg_sub]
  rfl

theorem shift_cat (e : ι ≃ ι) : shift e * cat ι = cat ι := by
  rw [cat,mul_sub,shift_same,shift_same]

theorem ZZ_same (i j : ι) (b : Bool) : Z i * Z j * same b ι = same b ι := by
  ext σ τ
  rw [mul_assoc,Z,Z,Matrix.diagonal_mul,Matrix.diagonal_mul]
  by_cases h : σ = (fun _ => b)
  · subst σ; cases b <;> simp [same,spin]
  · simp [same,h]

theorem ZZ_cat (i j : ι) : Z i * Z j * cat ι = cat ι := by
  rw [cat,mul_sub,ZZ_same,ZZ_same]

variable {n : ℕ}

theorem cat_op (i : Fin n) : (along n periodic).op i * cat (Fin n) = cat (Fin n) := by
  by_cases hi : i.val + 1=n
  · rw [along_seam _ _ hi,smul_mul_assoc,mul_assoc,ZZ_cat,flip_cat]
    simp [periodic]
  · rw [along_inside _ _ hi,ZZ_cat]

theorem cat_pq (i : Fin n) : p (finRotate n i) * cat (Fin n) = q i * cat (Fin n) := by
  have e : p (finRotate n i) * q i * cat (Fin n) = cat (Fin n) := by
    simpa only [op,along,periodic,ite_self,one_smul] using cat_op i
  conv => lhs; rhs; rw [←e]
  rw [←mul_assoc,←mul_assoc,p_sq,one_mul]

theorem uniform_mode (z : ℂ) : ann n z Complex.I * uniform (Fin n) = 0 := by
  rw [ann,Complex.star_def,Complex.conj_I,neg_neg,wave,lin,Finset.sum_mul]
  exact Finset.sum_eq_zero fun i _ => by
    rw [atom,add_mul,smul_mul_assoc,smul_mul_assoc,uniform_pq,smul_neg,neg_add_cancel]

theorem cat_mode {z a : ℂ} (hz : z^n = 1) (ha : star a = z*a) :
    ann n z a * cat (Fin n) = 0 := by
  rw [ann, (along n periodic).wave_eq, Finset.sum_mul]
  refine Finset.sum_eq_zero fun i _ => ?_
  have e : z^(finRotate n i).val = z*z^i.val := by
    simpa only [along,periodic,ite_self,one_mul] using
      along_phase periodic (show z^n=periodic.sign from hz) i
  have k : waveFun n z (-star a) i = -waveFun n z a ((along n periodic).e i) := by
    change waveFun n z (-star a) i = -waveFun n z a (finRotate n i)
    rw [waveFun,waveFun,ha,e]
    ring
  rw [add_mul,smul_mul_assoc,smul_mul_assoc,k,neg_smul]
  change _ • (p (finRotate n i) * cat (Fin n)) + _ = _
  rw [cat_pq,add_neg_cancel]

end
end LinIsing.UISDC.RealSpin.Spin
