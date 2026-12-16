import IsingCommon.RealRootGrids

/-! Spectral resolution of the physical periodic cylinder with the spin inserted.
All the periodic signed occupations of odd length vanish identically. -/
namespace LinIsing.UISDC.RealSpin.Spin.Grid
noncomputable section
open Matrix CAR Matching FormFactor
open scoped Matrix BigOperators
variable {n : ℕ} [NeZero n] {x y : ℝ}
  (g : Grid n x y anti) (p : Grid n x y periodic)

theorem parity_vac : allFlip * g.vac = g.vac := by
  have h := g.charge [] (by simp)
  rw [occ_nil] at h
  simpa [anti] using h

theorem parity_insert : allFlip * insertSpin 0 g.vac = -insertSpin 0 g.vac := by
  rw [insertSpin,←mul_assoc,←mul_assoc,allFlip_p,neg_mul,mul_assoc,g.parity_vac,neg_mul]

theorem occ_self (s : List (Fin n)) : (p.occ s)ᴴ = p.occ s := by
  have h : p.vacᴴ = p.vac := p.frame.system.vac_self (List.nodup_finRange _)
  rw [occ,sector,conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,h,mul_assoc]

theorem odd_occ (s : List (Fin n)) (hs : Odd s.length) :
    p.occ s * insertSpin 0 g.vac = 0 := by
  have a : allFlip * p.occ s = p.occ s := by
    rw [p.parity,hs.neg_one_pow]
    simp [periodic]
  have b := congrArg Matrix.conjTranspose a
  rw [conjTranspose_mul,allFlip,Xs_adj,p.occ_self] at b
  have e : p.occ s * insertSpin 0 g.vac = -(p.occ s * insertSpin 0 g.vac) := by
    calc
      _ = (p.occ s * allFlip) * insertSpin 0 g.vac := by rw [show p.occ s * allFlip = p.occ s from b]
      _ = _ := by rw [mul_assoc,g.parity_insert,mul_neg]
  ext i j
  have t := congrArg (fun M => M i j) e
  simp only [Matrix.neg_apply] at t
  rw [Matrix.zero_apply]
  linear_combination t/2

def radial (s : List (Fin n)) : ℝ := lambda p.r / lambda g.r * (s.map p.r).prod

theorem scaled_periodic (s : List (Fin n)) (hs : Even s.length) :
    g.scaled * p.occ s = (g.radial p s:ℂ) • p.occ s := by
  rw [scaled,show g.mat = p.mat from rfl,smul_mul_assoc,p.eigen s hs,smul_smul,radial,
    div_eq_mul_inv,Complex.ofReal_mul,Complex.ofReal_mul,Complex.ofReal_mul,Complex.ofReal_inv]
  congr 1
  ring

def character (a k : ℕ) (s : List (Fin n)) : ℂ :=
  (g.radial p s:ℂ)^a * (s.map p.z).prod^k

theorem readout_term (a k : ℕ) (s : List (Fin n)) :
    (g.scaled^a * (shift (finRotate n))^k * p.occ s * insertSpin 0 g.vac).trace =
    if Even s.length then g.character p a k s * (p.occ s * insertSpin 0 g.vac).trace else 0 := by
  rcases Nat.even_or_odd s.length with es|os
  · simp only [es,ite_true]
    rw [mul_assoc (g.scaled^a),pow_action (p.momentum s es),mul_smul_comm,
      pow_action (g.scaled_periodic p s es),smul_smul,smul_mul_assoc,Matrix.trace_smul,
      smul_eq_mul,character,mul_comm ((s.map p.z).prod^k)]
  · simp only [Nat.not_even_iff_odd.mpr os,ite_false]
    rw [mul_assoc _ (p.occ s),g.odd_occ p s os,
      mul_zero,Matrix.trace_zero]

variable {w : ℕ} (A : Grid (len w) x y anti) (P : Grid (len w) x y periodic)

theorem readout (a k : ℕ) :
    A.vacuumTrace a k = ∑ s ∈ lists (len w), if Even s.length then
      A.character P a k s * (P.occ s * insertSpin 0 A.vac).trace else 0 := by
  simp only [←A.readout_term P a k,←Matrix.trace_sum,←Finset.sum_mul,←Finset.mul_sum,
    P.resolution,mul_one,vacuumTrace]

theorem signed_readout (a k : ℕ)
    {D C : Matrix (Fin (len w)) (Fin (len w)) ℂ}
    (d : ∀ i j,D i j = mixedD (len w) (P.z i) (P.a i) (A.z j) (A.a j))
    (c : ∀ i j,C i j = mixedC (len w) (P.z i) (P.a i) (A.z j) (A.a j))
    (det : D.det ≠ 0) (hi : Dᴴ = -Dᵀ)
    {W : Fin (len w) → ℝ} {u : Fin (len w) → Point}
    (hW : ∀ i, 0 < W i) (hf : Wick.Four (K u)) (hc : mixing W u * D = C) :
    A.vacuumTrace a k = ∑ s ∈ lists (len w), if Even s.length then
      A.character P a k s * ((‖D.det‖ * weight W u s:ℝ):ℂ) else 0 := by
  rw [A.readout P]
  apply Finset.sum_congr rfl
  intro s hs
  split
  next h =>
    congr 1
    exact spin_weight P.even P.frame A.frame P.twisted A.twisted d c det hi hW hf hc s
      (lists_nodup hs) (Nat.even_iff.mp h)
  next => rfl

end
end LinIsing.UISDC.RealSpin.Spin.Grid
