import IsingCommon.RealMomentum

/-! Determine vacuum quantum numbers by nonzero overlap with a simple
reference vacuum. This avoids a continuity or noncrossing hypothesis for
eigenvectors and works when the physical zero mode switches sign. -/
namespace LinIsing.UISDC.RealSpin.CAR
noncomputable section
open Matrix
open scoped Matrix
variable {Ω ι : Type*} [Fintype Ω] [DecidableEq Ω]
variable {A B : ι → Op Ω} {T H : Op Ω} {r r' : ι → ℂ} {l : List ι}

theorem System.fixes (ha : System A) (h : ∀ i,A i * H = 0) (l : List ι) :
    vacuum A l * H = H := by
  induction l with
  | nil => simp
  | cons i l ih =>
    have e := congrArg (fun a => a*H) (ha.localCAR i)
    rw [vacuum_cons,mul_assoc,ih]
    simpa only [block,add_mul,mul_assoc,h,mul_zero,add_zero,one_mul] using e

theorem Action.read_eigen (h : Action T A r) (ha : System A)
    (hl : l.Nodup) (hd : Fintype.card Ω = 2^l.length)
    (hh : H ≠ 0) (hf : ∀ i,A i * H = 0) {c : ℂ} (he : T * H = c • H) :
    (vacuum A l * T).trace = c := by
  have e := congrArg (fun z => z*H) (h.vacuum_eq ha hl hd)
  simp only [mul_assoc,smul_mul_assoc,ha.fixes hf,he] at e
  exact smul_left_injective ℂ hh e.symm

theorem Action.reference (h : Action T A r) (h' : Action T B r')
    (ha : System A) (hb : System B) (hl : l.Nodup) (hd : Fintype.card Ω = 2^l.length)
    (hn : (vacuum A l * vacuum B l).trace ≠ 0) :
    (vacuum A l * T).trace = (vacuum B l * T).trace := by
  have e : T * vacuum A l = vacuum A l * T := word_commute _ (fun i _ => h.commuting i)
  apply mul_right_cancel₀ hn
  have a := congrArg (fun z => (z * vacuum B l).trace) (h.vacuum_eq ha hl hd)
  simpa only [e,mul_assoc, h'.vacuum_eq hb hl hd, mul_smul_comm,smul_mul_assoc,
    Matrix.trace_smul,smul_eq_mul] using a.symm

end
end LinIsing.UISDC.RealSpin.CAR

namespace LinIsing.UISDC.RealSpin.Spin
noncomputable section
open Matrix CAR Matching
open scoped Matrix BigOperators
variable {n : ℕ} {z a b : Fin n → ℂ}

def refWeight (a b : ℂ) := (star b*a + b*star a)/2

theorem reference_overlap (he : Even n) (ha : Frame z a) (hb : Frame z b)
    (hne : ∀ i,refWeight (a i) (b i) ≠ 0) :
    (ground z a * ground z b).trace ≠ 0 := by
  let D := Matrix.diagonal (fun i => refWeight (a i) (b i))
  have d (i j : Fin n) :
      (modes z b j)ᴴ * modes z a i + modes z a i * (modes z b j)ᴴ = D i j • 1 := by
    dsimp only [D]
    rw [modes,modes,ann_adj,ann,wave_wave ha.pos,contraction,Matrix.diagonal_apply]
    by_cases e : i=j
    · subst j
      have hn : (n:ℂ) ≠ 0 := by exact_mod_cast ha.pos.ne'
      rw [mul_comm (star (z i)),ha.phase,geometric_one]
      simp only [ite_true,refWeight]
      congr 1
      field_simp
      ring
    · have ne : z i * star (z j) ≠ 1 := by
        intro h
        exact e (ha.injective (mul_right_cancel₀ (right_ne_zero_of_mul_eq_one (ha.phase j))
          (h.trans (ha.phase j).symm)))
      rw [mul_comm (star (z j)),geometric_zero (ha.diff i j) ne,mul_zero,zero_div]
      simp [e]
  have rev := reversal (List.nodup_finRange n) (fun i => by simp) (by simpa using he)
  have hu (a : Fin n → ℂ) : CAR.Reverser (word p (List.finRange n)) (modes z a) :=
    rev.reverser (fun i => lin_mem rev _ _)
  rw [ground,ground,overlap_det (A:=modes z a) (B:=modes z b) ha.system hb.system D d (spins_card n) rev.unit rev.inv
    (hu a) (hu b)]
  exact Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr
    (by dsimp only [D]; rw [Matrix.det_diagonal]; exact Finset.prod_ne_zero_iff.mpr fun i _ => hne i))

variable [NeZero n] {τ : Twist}

theorem characters (he : Even n) (ha : Frame z a) (hb : Frame z b)
    (ht : ∀ i, z i^n = τ.sign) (hne : ∀ i,refWeight (a i) (b i) ≠ 0)
    {H : Op (Row (Fin n))} (hh : H ≠ 0)
    (hf : ∀ i,modes z b i * H = 0)
    (hp : allFlip * H = (-τ.sign) • H) (hk : shift (finRotate n) * H = H) :
    (ground z a * allFlip).trace = -τ.sign ∧
    (ground z a * twisted n τ).trace = 1 := by
  have h := reference_overlap he ha hb hne
  have hl := List.nodup_finRange n
  have hd : Fintype.card (Row (Fin n)) = 2^(List.finRange n).length := by simp
  have hv : twisted n τ * H = (1:ℂ) • H := by rw [twisted_agrees τ hp,hk,one_smul]
  exact ⟨((parity_action z a he).reference (parity_action z b he) ha.system hb.system hl hd h).trans
    ((parity_action z b he).read_eigen hb.system hl hd hh hf hp),
    ((twisted_action ha ht).reference (twisted_action hb ht) ha.system hb.system hl hd h).trans
    ((twisted_action hb ht).read_eigen hb.system hl hd hh hf hv)⟩

end
end LinIsing.UISDC.RealSpin.Spin
