import IsingCommon.RealFourierClifford
import IsingCommon.RealSignedWeight

/-! The correlation numerator involves precisely an insertion of the
spin at site zero between two opposite-twist Fourier systems. -/
namespace LinIsing.UISDC.RealSpin.Spin
noncomputable section
open Matrix CAR FormFactor
open scoped Matrix BigOperators
variable {ι κ : Type*} [Fintype ι] [LinearOrder ι]

theorem inserted_system {A : κ → Op (Row ι)} (h : System A) (k : ι) :
    System (fun i => insertSpin k (A i)) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro i
    rw [←insertSpin_mul,h.nilp]
    simp [insertSpin]
  · intro i
    rw [insertSpin_adj,←insertSpin_mul,←insertSpin_mul]
    unfold insertSpin
    rw [←add_mul,←mul_add,h.localCAR,mul_one,p_sq]
  · intro i j
    rw [←insertSpin_mul,←insertSpin_mul,h.skew]
    simp [insertSpin]
  · intro i j hij
    rw [insertSpin_adj,←insertSpin_mul,←insertSpin_mul,h.mixed i j hij]
    simp [insertSpin]

def mixedD (n : ℕ) (z a w b : ℂ) :=
  (n:ℂ)⁻¹ * (-star w*z*star b*a - b*star a) / (1-star w*z)
def mixedC (n : ℕ) (z a w b : ℂ) :=
  (n:ℂ)⁻¹ * (-w*z*b*a + star b*star a) / (1-w*z)

variable {n : ℕ} {z w : ℂ}
theorem spin_D (hn : 0 < n) (hz : z^n = 1) (hw : w^n = -1) (a b : ℂ) :
    (insertSpin ⟨0,hn⟩ (ann n w b))ᴴ * ann n z a +
      ann n z a * (insertSpin ⟨0,hn⟩ (ann n w b))ᴴ = mixedD n z a w b • 1 := by
  have e : (star w*z)^n = -1 := by rw [mul_pow,←star_pow,hw,hz,star_neg,star_one,mul_one]
  have d : 1-star w*z ≠ 0 := by
    intro h
    rw [←sub_eq_zero.mp h,one_pow] at e
    norm_num at e
  rw [insertSpin_adj,ann_adj,ann,spin_wave hn,contraction,geometric_odd e]
  congr 1
  unfold mixedD
  field_simp
  ring

theorem spin_C (hn : 0 < n) (hz : z^n = 1) (hw : w^n = -1) (a b : ℂ) :
    insertSpin ⟨0,hn⟩ (ann n w b) * ann n z a +
      ann n z a * insertSpin ⟨0,hn⟩ (ann n w b) = mixedC n z a w b • 1 := by
  have e : (w*z)^n = -1 := by rw [mul_pow,hw,hz,mul_one]
  have d : 1-w*z ≠ 0 := by
    intro h
    rw [←sub_eq_zero.mp h,one_pow] at e
    norm_num at e
  rw [ann,ann,spin_wave hn,contraction,geometric_odd e]
  congr 1
  unfold mixedC
  field_simp
  ring

def modes (z a : Fin n → ℂ) (i : Fin n) := ann n (z i) (a i)
def ground (z a : Fin n → ℂ) := vacuum (modes z a) (List.finRange n)

theorem insertSpin_vacuum (k : ι) (A : κ → Op (Row ι)) (l : List κ) :
    vacuum (fun i => insertSpin k (A i)) l = insertSpin k (vacuum A l) := by
  induction l with
  | nil => simp [insertSpin,p_sq]
  | cons i l ih =>
    rw [vacuum_cons,vacuum_cons,ih,block,insertSpin_adj,←insertSpin_mul,←insertSpin_mul]
    rfl

theorem spins_card (n : ℕ) : Fintype.card (Row (Fin n)) = 2 ^ n := by
  simp [Row]

theorem spin_weight {z a w b : Fin n → ℂ} (he : Even n)
    (A : Frame z a) (B : Frame w b) (hz : ∀ i, z i ^ n = 1) (hw : ∀ j, w j ^ n = -1)
    {D C : Matrix (Fin n) (Fin n) ℂ}
    (d : ∀ i j,D i j = mixedD n (z i) (a i) (w j) (b j))
    (c : ∀ i j,C i j = mixedC n (z i) (a i) (w j) (b j))
    (det : D.det ≠ 0) (hi : Dᴴ = -Dᵀ)
    {W : Fin n → ℝ} {u : Fin n → Point}
    (hW : ∀ i, 0 < W i) (hf : Wick.Four (K u)) (hc : mixing W u * D = C)
    (s : List (Fin n)) (hnd : s.Nodup) (hs : s.length % 2 = 0) :
    (sector (modes z a) (ground z a) s * insertSpin ⟨0,A.pos⟩ (ground w b)).trace =
      ((‖D.det‖ * weight W u s:ℝ):ℂ) := by
  let U := word p (List.finRange n)
  have hU : Reversal U := reversal (List.nodup_finRange n) (fun i => by simp) (by simpa using he)
  have a' (i) : modes z a i ∈ oddSpace U := lin_mem hU _ _
  have b' (i) : insertSpin ⟨0,A.pos⟩ (modes w b i) ∈ oddSpace U :=
    insertSpin_mem hU _ _ _
  rw [ground,ground,←insertSpin_vacuum]
  apply signed_weight (A:=modes z a) A.system (inserted_system B.system _) (spins_card n)
    hU.unit hU.inv (hU.reverser a') (hU.reverser b')
    (show (allFlip : Op (Row (Fin n)))*allFlip = 1 from Xs_inv _)
    (Xs_adj _) (fun i => (a' i).1) (fun i => (b' i).1)
    _ _ det hi hW hf hc s hnd hs
  · intro i j
    rw [d]
    exact spin_D A.pos (hz i) (hw j) _ _
  · intro i j
    rw [c]
    exact spin_C A.pos (hz i) (hw j) _ _

end
end LinIsing.UISDC.RealSpin.Spin
