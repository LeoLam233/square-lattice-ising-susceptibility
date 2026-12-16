import IsingCommon.RealReferenceStates

/-! Discrete vacuum characters: anti-periodic vacuum has charge +1;
the signed periodic vacuum has charge −1. Both have zero momentum. -/
namespace LinIsing.UISDC.RealSpin.Spin
noncomputable section
open Matrix CAR Matching
open scoped Matrix
variable {n : ℕ} {z a b : Fin n → ℂ}

structure Character (τ : Twist) (z a : Fin n → ℂ) [NeZero n] : Prop where
  parity : (ground z a * allFlip).trace = -τ.sign
  momentum : (ground z a * twisted n τ).trace = 1

theorem Frame.constantI (f : Frame z a) : Frame z (fun _ => Complex.I) := by
  refine ⟨f.pos,f.phase,?_,f.roots,f.diff,f.injective,?_⟩
  · intro i
    rw [Complex.star_def,Complex.conj_I,mul_neg,Complex.I_mul_I,neg_neg]
  · intro i j _
    rw [Complex.star_def,Complex.conj_I,neg_mul_neg]

theorem Frame.aligned (f : Frame z a) (hb : ∀ i,b i * star (b i) = 1)
    (he : ∀ i, star (b i) = z i * b i) : Frame z b := by
  refine ⟨f.pos,f.phase,hb,f.roots,f.diff,f.injective,?_⟩
  intro i j hij
  rw [he,he,mul_mul_mul_comm,hij,one_mul]

variable [NeZero n]

theorem anti_character (he : Even n) (f : Frame z a) (hz : ∀ i,z i^n = -1)
    (hn : ∀ i,a i ≠ star (a i)) : Character anti z a := by
  have h (i) : refWeight (a i) Complex.I ≠ 0 := by
    unfold refWeight
    rw [Complex.star_def,Complex.conj_I,neg_mul,neg_add_eq_sub,←mul_sub]
    exact div_ne_zero (mul_ne_zero Complex.I_ne_zero (sub_ne_zero.mpr (hn i).symm)) (by norm_num)
  have hf : allFlip * uniform (Fin n) = (-anti.sign) • uniform (Fin n) := by
    rw [show -anti.sign = 1 by simp [anti],one_smul]
    exact uniform_perm _
  exact ⟨(characters he f f.constantI hz h uniform_ne (fun i => uniform_mode _) hf
    (uniform_perm _)).1,
    (characters he f f.constantI hz h uniform_ne (fun i => uniform_mode _) hf (uniform_perm _)).2⟩

theorem periodic_character (he : Even n) (f : Frame z a) (hz : ∀ i,z i^n = 1)
    (hb : ∀ i,b i * star (b i) = 1) (h' : ∀ i, star (b i) = z i * b i)
    (hn : ∀ i, refWeight (a i) (b i) ≠ 0) : Character periodic z a := by
  have hf : allFlip * cat (Fin n) = (-periodic.sign) • cat (Fin n) := by
    rw [flip_cat,show periodic.sign = 1 by rfl,neg_one_smul]
  have h := characters (τ:=periodic) he f (f.aligned hb h') hz hn cat_ne
    (fun i => cat_mode (hz i) (h' i)) hf (shift_cat _)
  exact ⟨h.1,h.2⟩

theorem Character.eigen {τ : Twist} (k : Character τ z a) (he : Even n) (f : Frame z a)
    (ht : ∀ i,z i^n = τ.sign) (s : List (Fin n)) :
    let P := sector (modes z a) (ground z a) s
    allFlip * P = (-τ.sign * (-1:ℂ)^s.length) • P ∧
    twisted n τ * P = (s.map z).prod • P := by
  have hl := List.nodup_finRange n
  have hd : Fintype.card (Row (Fin n)) = 2^(List.finRange n).length := by simp
  have e := (parity_action z a he).eigen (l:=List.finRange n) f.system hl hd s
  have j := (twisted_action f ht).eigen (l:=List.finRange n) f.system hl hd s
  have d (s : List (Fin n)) : (s.map fun _ => (-1:ℂ)).prod = (-1:ℂ)^s.length := by
    induction s with
    | nil => simp
    | cons i l ih => simp only [List.map_cons,List.prod_cons,ih,List.length_cons,pow_succ,mul_comm]
  rw [←ground,k.parity,d] at e
  rw [←ground,k.momentum,one_mul] at j
  exact ⟨e,j⟩

end
end LinIsing.UISDC.RealSpin.Spin
