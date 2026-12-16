import IsingCommon.RealJordanWigner
import IsingCommon.RealVacuumOverlap

/-! A single inverse and reversal for both twists, provided by the product
of all real symmetric Majoranas. This product also inverts both interactions. -/
namespace LinIsing.UISDC.RealSpin.Spin
noncomputable section
open Matrix CAR
open scoped Matrix
variable {ι : Type*} [Fintype ι] [LinearOrder ι]

theorem p_unitary (l : List ι) :
    (word p l)ᴴ * word p l = 1 ∧ word p l * (word p l)ᴴ = 1 := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [word_cons,Matrix.conjTranspose_mul,p_adj]
    constructor
    · rw [mul_assoc,←mul_assoc (p _),p_sq,one_mul,ih.1]
    · rw [mul_assoc,←mul_assoc (word _ _),ih.2,one_mul,p_sq]

theorem word_pq (l : List ι) (j : ι) :
    word p l * q j = ((-1:ℂ)^l.length) • (q j * word p l) := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [word_cons,mul_assoc,ih,mul_smul_comm,←mul_assoc,pq_skew,neg_mul,
      mul_assoc,List.length_cons,pow_succ,mul_smul,neg_one_smul]

theorem word_pp {l : List ι} (hl : l.Nodup) (j : ι) :
    word p l * p j = ((-1:ℂ)^l.length) • (if j ∈ l then -(p j * word p l)
      else p j * word p l) := by
  induction l with
  | nil => simp
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp hl
    rw [word_cons,mul_assoc,ih hl,mul_smul_comm,List.length_cons,pow_succ,mul_smul,
      neg_one_smul]
    by_cases e : j = i
    · subst j
      simp only [hi,ite_false,List.mem_cons,true_or,ite_true,neg_neg]
    · simp only [List.mem_cons, or_iff_right e]
      split <;> simp only [mul_neg,←mul_assoc,p_skew (Ne.symm e),neg_mul,neg_neg]

structure Reversal (U : Op (Row ι)) : Prop where
  unit : Uᴴ * U = 1
  inv : U * Uᴴ = 1
  first : ∀ i, U * p i = -(p i * U)
  second : ∀ i, U * q i = q i * U

theorem reversal {l : List ι} (hl : l.Nodup) (h : ∀ i, i ∈ l) (he : Even l.length) :
    Reversal (word p l) := by
  refine ⟨(p_unitary l).1,(p_unitary l).2,?_,?_⟩
  · intro i
    simp only [word_pp hl i,h i,ite_true,he.neg_one_pow,one_smul]
  · intro i
    rw [word_pq,he.neg_one_pow,one_smul]

variable {U : Op (Row ι)}

def oddSpace (U : Op (Row ι)) : Submodule ℂ (Op (Row ι)) where
  carrier := {A | allFlip * A = -(A * allFlip) ∧ U * Aᵀ = -(A * U)}
  zero_mem' := by simp
  add_mem' := by
    rintro A B ⟨a,a'⟩ ⟨b,b'⟩
    change _ ∧ _
    simp only [Matrix.transpose_add, mul_add, add_mul,a,a',b,b',neg_add,and_self]
  smul_mem' := by
    rintro r A ⟨a,a'⟩
    change _ ∧ _
    simp only [Matrix.transpose_smul,mul_smul_comm,smul_mul_assoc,a,a',smul_neg,and_self]

theorem Reversal.p_mem (h : Reversal U) (i : ι) : p i ∈ oddSpace U :=
  ⟨allFlip_p i, by rw [p_transpose,h.first]⟩

theorem Reversal.q_mem (h : Reversal U) (i : ι) : q i ∈ oddSpace U :=
  ⟨allFlip_q i, by rw [q_transpose,mul_neg,h.second]⟩

theorem Reversal.adj_mem (h : Reversal U) {A : Op (Row ι)} (ha : A ∈ oddSpace U) :
    Aᴴ ∈ oddSpace U := by
  obtain ⟨a,b⟩ := ha
  have f : (allFlip : Op (Row ι))ᴴ = allFlip := Xs_adj _
  constructor
  · have e := congrArg Matrix.conjTranspose a
    rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_neg,Matrix.conjTranspose_mul,f] at e
    rw [e,neg_neg]
  · have e := congrArg Matrix.conjTranspose b
    rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_neg,Matrix.conjTranspose_mul] at e
    have t : Aᴴᵀ = Aᵀᴴ := by rfl
    have k := congrArg (fun z => U*z*U) e
    simp only [mul_neg,neg_mul,mul_assoc,h.unit,mul_one,← mul_assoc U Uᴴ,h.inv,one_mul] at k
    rw [t]
    exact k

theorem Reversal.reverser {κ : Type*} (h : Reversal U) {A : κ → Op (Row ι)}
    (ha : ∀ i, A i ∈ oddSpace U) : CAR.Reverser U A :=
  ⟨fun i => (ha i).2,fun i => (h.adj_mem (ha i)).2⟩

end
end LinIsing.UISDC.RealSpin.Spin
