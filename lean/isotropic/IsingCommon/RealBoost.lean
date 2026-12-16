import IsingCommon.RealCARSpectrum

/-! A transfer factor for one involution and a finite sweep of independent
bonds. The inverse and the trace argument are independent of the couplings. -/
namespace LinIsing.UISDC.RealSpin.Spin
noncomputable section
open Matrix CAR
open scoped Matrix BigOperators
variable {Ω ι : Type*} [Fintype Ω] [DecidableEq Ω]

def boost (u v : ℂ) (K : Op Ω) : Op Ω := u • 1 + v • K
def sweep (l : List ι) (u v : ℂ) (K : ι → Op Ω) := word (fun i => boost u v (K i)) l

variable {K A B U : Op Ω} {u v : ℂ}

theorem boost_inv (hu : u^2-v^2=1) (hk : K*K = 1) :
    boost u (-v) K * boost u v K = 1 := by
  rw [boost,boost,add_mul,mul_add,mul_add]
  simp only [smul_mul_assoc,mul_smul_comm,one_mul,mul_one,hk,smul_smul,
    neg_mul,mul_comm v u,neg_smul,smul_neg]
  rw [←add_assoc,add_neg_cancel_right,←sub_eq_add_neg,←sub_smul,←sq,←sq,hu,one_smul]

theorem boost_comm (u v : ℂ) (h : K * A = A * K) :
    boost u v K * A = A * boost u v K := by
  simp only [boost,add_mul,mul_add,smul_mul_assoc,mul_smul_comm,one_mul,mul_one,h]

theorem boost_move (u v : ℂ) (h : U * K = -(K * U)) :
    U * boost u v K = boost u (-v) K * U := by
  simp only [boost,add_mul,mul_add,smul_mul_assoc,mul_smul_comm,one_mul,mul_one,h,
    neg_smul,smul_neg,neg_mul]

theorem boost_act (hu : u^2-v^2=1) (hk : K*K = 1) (h : A * K = -(K * A)) :
    boost u v K * A = ((u^2+v^2) • A + (2*u*v) • (K*A)) * boost u v K := by
  have e : K*A*K = -A := by rw [mul_assoc,h,mul_neg,←mul_assoc,hk,one_mul]
  have f : u*(u^2+v^2) - v*(2*u*v) = u := by linear_combination u*hu
  have g : u*(2*u*v) - v*(u^2+v^2) = v := by linear_combination v*hu
  simp only [boost,add_mul,mul_add,smul_mul_assoc,mul_smul_comm,one_mul,mul_one,e,h,smul_neg,
    smul_smul,smul_add]
  rw [add_comm (-_ : Op Ω) (-_),add_add_add_comm,←sub_eq_add_neg,←sub_eq_add_neg,
    ←sub_smul,←sub_smul,←mul_add,←mul_add,f,g]

variable {E : ι → Op Ω} {l : List ι} {i : ι}

theorem sweep_comm (u v : ℂ) (h : ∀ j ∈ l, A * E j = E j * A) :
    A * sweep l u v E = sweep l u v E * A :=
  word_commute A (fun j hj => (boost_comm u v (h j hj).symm).symm)

theorem sweep_move (u v : ℂ) (h : ∀ j, U * E j = -(E j * U)) (l : List ι) :
    U * sweep l u v E = sweep l u (-v) E * U := by
  induction l with
  | nil => simp [sweep]
  | cons i l ih =>
    simp only [sweep,word_cons] at ih ⊢
    rw [←mul_assoc,boost_move u v (h i),mul_assoc,ih,mul_assoc]

theorem sweep_inv (hu : u^2-v^2=1) (hk : ∀ i,E i * E i = 1)
    (hc : ∀ i j,E i * E j = E j * E i) (l : List ι) :
    sweep l u (-v) E * sweep l u v E = 1 := by
  induction l with
  | nil => simp [sweep]
  | cons i l ih =>
    have t : boost u v (E i) * sweep l u (-v) E = sweep l u (-v) E * boost u v (E i) :=
      sweep_comm _ _ (fun j _ => boost_comm _ _ (hc i j))
    change boost u (-v) (E i) * sweep l u (-v) E * (boost u v (E i) * sweep l u v E) = 1
    rw [mul_assoc,←mul_assoc (sweep l u (-v) E),←t,mul_assoc (boost u v (E i)),ih,mul_one,
      boost_inv hu (hk i)]

theorem sweep_adj (hu : star u = u) (hv : star v = v) (hk : ∀ i,(E i)ᴴ = E i)
    (hc : ∀ i j,E i * E j = E j * E i) (l : List ι) :
    (sweep l u v E)ᴴ = sweep l u v E := by
  induction l with
  | nil => simp [sweep]
  | cons i l ih =>
    have e : (boost u v (E i))ᴴ = boost u v (E i) := by
      simp only [boost,Matrix.conjTranspose_add,Matrix.conjTranspose_smul,Matrix.conjTranspose_one,
        hu,hv,hk]
    change (boost u v (E i) * sweep l u v E)ᴴ = boost u v (E i) * sweep l u v E
    rw [Matrix.conjTranspose_mul,ih,e, sweep_comm u v (fun j _ => boost_comm _ _ (hc i j))]

theorem sweep_local (u v : ℂ) (h : boost u v (E i) * A = B * boost u v (E i))
    (ha : ∀ j, i ≠ j → A * E j = E j * A) (hb : ∀ j, i ≠ j → B * E j = E j * B)
    (hl : l.Nodup) (hi : i ∈ l) : sweep l u v E * A = B * sweep l u v E := by
  induction l with
  | nil => simp at hi
  | cons j l ih =>
    obtain ⟨hj,hl⟩ := List.nodup_cons.mp hl
    change boost u v (E j) * sweep l u v E * A = B * (boost u v (E j) * sweep l u v E)
    rcases List.mem_cons.mp hi with e|e
    · subst j
      rw [mul_assoc,←sweep_comm u v (fun k hk => ha k (by rintro rfl; exact hj hk)),
        ←mul_assoc,h,mul_assoc]
    · have ne : i ≠ j := by rintro rfl; exact hj e
      rw [mul_assoc,ih hl e,←mul_assoc,boost_comm _ _ (hb j ne).symm,mul_assoc]

end
end LinIsing.UISDC.RealSpin.Spin
