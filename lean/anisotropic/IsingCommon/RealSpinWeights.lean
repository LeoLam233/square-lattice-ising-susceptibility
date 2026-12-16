import IsingCommon.RealVacuumOverlap
import IsingCommon.RealWick

/-!
# Occupation weights from a two-mode calculation

For the spin-inserted vacuum Q, the data needed from the Fourier calculation
are: a nonzero vacuum overlap, the parity of Q and P, and annihilators Y
killing Q whose anticommutators with X† form the identity. The scalar
product formula then follows for every even list, including the vacuum.
-/
namespace LinIsing.UISDC.RealSpin.CAR
noncomputable section
open Matrix
open scoped Matrix
variable {ι Ω : Type*} [Fintype Ω] [DecidableEq Ω]
variable {X Y : ι → Op Ω} {P Q T : Op Ω} {l : List ι}

def coeff (P Q : Op Ω) : Op Ω →ₗ[ℂ] ℂ where
  toFun z := (P * z * Q).trace
  map_add' x y := by rw [mul_add,add_mul,Matrix.trace_add]
  map_smul' c x := by
    simp only [RingHom.id_apply, mul_smul_comm, smul_mul_assoc, Matrix.trace_smul]

theorem coeff_norm (hP : P * P = P) (htP : P.trace = 1)
    (hQ : Q * Q = Q) (htQ : Q.trace = 1)
    (hs : Pᴴ = P) (hs' : Qᴴ = Q) (z : Op Ω) :
    (‖coeff P Q z‖:ℂ)^2 = (P * Q).trace * (zᴴ * P * z * Q).trace := by
  have k : P * (P*z) = P*z := by rw [← mul_assoc,hP]
  have e := mixed_rank_one hP htP hQ htQ k hQ hs hs'
  rw [Matrix.conjTranspose_mul, hs, hs', hQ, ← mul_assoc, mul_assoc zᴴ P P, hP,
    Complex.star_def,Complex.mul_conj'] at e
  exact e

theorem fixed_by_vac (h : System X) {Z : Op Ω} (hZ : ∀ i ∈ l, Z * (X i)ᴴ = 0) :
    Z * vacuum X l = Z := by
  induction l with
  | nil => simp
  | cons i l ih =>
    have k : Z * block X i = Z := by
      have e := congrArg (fun a => Z * a) (h.localCAR i)
      simpa only [block,mul_add,← mul_assoc,hZ i (by simp),zero_mul,add_zero,mul_one] using e
    rw [vacuum_cons,← mul_assoc,k,ih (fun j hj => hZ j (by simp [hj]))]

theorem parity_trace (hT : T * T = 1) (hP : T * P = P * T)
    {z : Op Ω} (hz : T * z = -(z * T)) : (P * z).trace = 0 := by
  have e : (P * z).trace = -(P * z).trace := by
    calc
      _ = ((P * z * T) * T).trace := by rw [mul_assoc,hT,mul_one]
      _ = _ := by
        rw [Matrix.trace_mul_comm,← mul_assoc,← mul_assoc,hP,mul_assoc P T z,hz,mul_neg,neg_mul,
          mul_assoc,mul_assoc,hT,mul_one, Matrix.trace_neg]
  have k : (2:ℂ) * (P * z).trace = 0 := by rw [two_mul, ← sub_neg_eq_add, ← e,sub_self]
  exact (mul_eq_zero.mp k).resolve_left (by norm_num)

theorem replace_on_left (h : System X) (hl : l.Nodup) (hd : Fintype.card Ω = 2 ^ l.length)
    (hT : T * T = 1) (hP : T * vacuum X l = vacuum X l * T)
    {z : Op Ω} (hz : T * z = -(z * T))
    (hk : ∀ j ∈ l, z * (X j)ᴴ = -((X j)ᴴ * z)) :
    vacuum X l * z = 0 := by
  have e : vacuum X l * z * vacuum X l = vacuum X l * z := by
    apply fixed_by_vac h
    intro i hi
    rw [mul_assoc,hk i hi,mul_neg,← mul_assoc,h.kill_adj hl hi,zero_mul,neg_zero]
  rw [← e,rank_one_sandwich (h.vac_idem hl) (h.unit_tr hl hd),parity_trace hT hP hz,zero_smul]

theorem coeff_modes (h : System X) {M : ι → ι → ℂ}
    (hr : ∀ i, Y i * Q = 0) (hl : ∀ i, P * Y i = P * X i)
    (hc : ∀ i j, Y i * X j + X j * Y i = M i j • 1) :
    Wick.Modes X Y (coeff P Q) M := by
  refine ⟨?_,?_,h.nilp,h.skew,hc⟩
  · intro i z
    change (P * (Y i * z) * Q).trace = (P * (X i * z) * Q).trace
    rw [← mul_assoc,hl,mul_assoc P]
  · intro i z
    change (P * (z * Y i) * Q).trace = 0
    rw [mul_assoc,mul_assoc,hr,mul_zero,mul_zero,Matrix.trace_zero]

theorem weights {K : ι → ι → ℂ} {w : ι → ℂ}
    (hP : P * P = P) (htP : P.trace = 1) (hQ : Q * Q = Q) (htQ : Q.trace = 1)
    (hs : Pᴴ = P) (hs' : Qᴴ = Q)
    {p : ℝ} (hp : (P * Q).trace = (p:ℂ)) (hp0 : p ≠ 0)
    (f : Wick.Four K) (h : Wick.Modes X Y (coeff P Q) (Wick.moment K w))
    (s : List ι) (hnd : s.Nodup) (hn : ∀ i ∈ s, w i ≠ 0) (he : s.length % 2 = 0) :
    (sector X P s * Q).trace = (p:ℂ) * (‖(s.map w).prod * Wick.pairProd K s‖:ℂ)^2 := by
  have a := coeff_norm hP htP hQ htQ hs hs' (word X s)
  have b : coeff P Q 1 = (p:ℂ) := by change (P * 1 * Q).trace = _; rw [mul_one,hp]
  rw [word,Wick.product_rule f h s hnd hn he,b,hp,mul_assoc _ _ (Wick.pairProd K s),
    norm_mul,Complex.norm_real,Complex.ofReal_mul,mul_pow, ← Complex.ofReal_pow,
    Real.norm_eq_abs,sq_abs,Complex.ofReal_pow] at a
  apply mul_left_cancel₀ (show (p:ℂ) ≠ 0 by exact_mod_cast hp0)
  rw [← mul_assoc,← sq]
  exact a.symm

end
end LinIsing.UISDC.RealSpin.CAR
