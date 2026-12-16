import IsingCommon.RealCARSpectrum

/-! Vacuum normalization from a self-adjoint invertible transfer matrix and
an explicit similarity between it and its inverse. -/
namespace LinIsing.UISDC.RealSpin.CAR
noncomputable section
open Matrix
open scoped Matrix BigOperators
variable {Ω ι : Type*} [Fintype Ω] [DecidableEq Ω]
variable {A : ι → Op Ω} {T U V : Op Ω} {r : ι → ℂ}

theorem selfadjoint_action (ht : Tᴴ = T) (hr : ∀ i, r i ≠ 0) (hs : ∀ i, star (r i) = r i)
    (h : ∀ i,T * A i = (r i)⁻¹ • (A i * T)) : Action T A r := by
  have e (i) : r i • (T*A i) = A i * T := by
    rw [h,smul_smul,mul_inv_cancel₀ (hr i),one_smul]
  apply action_mk _ e hr
  intro i
  have a := congrArg Matrix.conjTranspose (e i)
  rw [Matrix.conjTranspose_smul,Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,ht,hs] at a
  exact a.symm

theorem Action.inv (ht : Action T A r) (hr : ∀ i, r i ≠ 0)
    (he : U*T=1) (he' : T*U=1) : Action U A (fun i => (r i)⁻¹) := by
  constructor
  · intro i
    have a := congrArg (fun x => U*x*U) (ht.commuting i)
    simp only [←mul_assoc,he,one_mul] at a
    rw [mul_assoc _ T U,he',mul_one] at a
    exact a.symm
  · intro i
    have a := congrArg (fun x => U*x*U) (ht.raise i)
    simp only [←mul_assoc,he,one_mul,mul_smul_comm,smul_mul_assoc] at a
    rw [mul_assoc _ T U,he',mul_one] at a
    rw [a,smul_smul,inv_mul_cancel₀ (hr i),one_smul]

theorem Action.normalize (ht : Action T A r) (hr : ∀ i, r i ≠ 0) (hp : ∀ i, 1+r i ≠ 0)
    (he : U*T=1) (he' : T*U=1) (hv : Vᴴ * V = 1) (hv' : V * Vᴴ = 1)
    (h : V*T = U*V) (ha : System A) {l : List ι} (hl : l.Nodup)
    (hd : Fintype.card Ω = 2^l.length) :
    (vacuum A l * T).trace ^ 2 * (l.map r).prod = 1 := by
  apply ht.scale (ht.inv hr he he') ha hl hd he _ hr hp
  calc
    T.trace = (Vᴴ * (V*T)).trace := by rw [←mul_assoc,hv,one_mul]
    _ = U.trace := by rw [h,Matrix.trace_mul_comm,mul_assoc,hv',mul_one]

end
end LinIsing.UISDC.RealSpin.CAR
