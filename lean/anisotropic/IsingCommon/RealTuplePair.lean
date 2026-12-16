import IsingCommon.RealTupleCount
import IsingCommon.RealParticleProfile

/-! Symmetry and exact diagonal cancellation of the finite-volume factors. -/
namespace LinIsing.UISDC.RealSpin.Particles
noncomputable section
open Spin Curve Wick
open scoped BigOperators
variable {ι : Type*} {d : ℕ}

theorem pair_symm (K : ι → ι → ℝ) (h : ∀ i j,K i j=K j i) {u t : List ι}
    (hp : u.Perm t) : pairProd K u = pairProd K t := by
  induction hp with
  | nil => rfl
  | cons i p ih => rw [pairProd,pairProd,ih,(p.map (K i)).prod_eq]
  | swap i j l =>
    simp only [pairProd,List.map_cons,List.prod_cons,h i j]
    ring
  | trans _ _ ih jh => exact ih.trans jh

theorem pair_diag (K : ι → ι → ℝ) (h : ∀ i,K i i = 0) (u : List ι)
    (hu : ¬u.Nodup) : pairProd K u = 0 := by
  induction u with
  | nil => exact (hu .nil).elim
  | cons i t ih =>
    rw [pairProd]
    by_cases hi : i ∈ t
    · rw [List.prod_eq_zero (List.mem_map.mpr ⟨i,hi,h i⟩),zero_mul]
    · rw [ih (fun a => hu (List.nodup_cons.mpr ⟨hi,a⟩)),mul_zero]

theorem pair_tuple (K : ι → ι → ℝ) (r : Fin d → ι) :
    pairProd K (List.ofFn r) =
      ∏ i, ∏ j ∈ Finset.univ.filter (i<·),K (r i) (r j) := by
  induction d with
  | zero => simp [pairProd]
  | succ d ih =>
    rw [List.ofFn_succ,pairProd,List.map_ofFn,Fin.prod_ofFn,ih,Fin.prod_univ_succ]
    simp only [Finset.prod_filter,Fin.prod_univ_succ,Fin.not_lt_zero,Fin.succ_pos,
      Fin.succ_lt_succ_iff,ite_false,ite_true,one_mul,Function.comp_apply]

theorem pair_swap (β r t θ φ : ℝ) : pair β r t θ φ = pair β t r φ θ := by
  rw [pair,pair,show (θ-φ)/2 = -((φ-θ)/2) by ring,Real.sin_neg,neg_sq,mul_comm r t]
  ring

theorem positive_perm (w : ℕ) (q : Phase) (x y : ℝ) (a k : ℕ)
    (u t : List (Fin (len w))) (h : u.Perm t) :
    (evenFan w).positiveTerm q x y a k u = (evenFan w).positiveTerm q x y a k t := by
  let v := evenFan w
  have z : ∀ i j,v.Kt x y i j = v.Kt x y j i := fun i j => pair_swap _ _ _ _ _
  rw [Fan.positiveTerm,Fan.positiveTerm,waveTerm,waveTerm,weightTerm,weightTerm,
    (h.map (v.rt x y)).prod_eq,(h.map (fun i => phase (v.θ i))).prod_eq,
    (h.map (v.Wt x y)).prod_eq,pair_symm _ z h]

theorem positive_diag (w : ℕ) (q : Phase) (x y : ℝ) (a k : ℕ)
    (t : List (Fin (len w))) (h : ¬t.Nodup) :
    (evenFan w).positiveTerm q x y a k t = 0 := by
  have z : ∀ i,(evenFan w).Kt x y i i = 0 := by
    intro i
    simp [Fan.Kt,matrixPair,pair]
  simp only [Fan.positiveTerm,weightTerm,pair_diag _ z t h,mul_zero,Complex.ofReal_zero]

end
end LinIsing.UISDC.RealSpin.Particles
