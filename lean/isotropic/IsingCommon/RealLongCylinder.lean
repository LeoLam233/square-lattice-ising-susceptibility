import IsingCommon.RealPositiveLimit

/-! Long-cylinder limit on the actual periodic spin transfer. The data used
here are finite spectral parameters and elementary two-by-two identities. -/
namespace LinIsing.UISDC.RealSpin.Spin
noncomputable section
open Matrix CAR Matching Filter
open scoped Matrix Topology BigOperators
variable {n : ℕ} [NeZero n] {x y : ℝ} {τ : Twist}

/-- Checked conditions for the finite Fourier diagonalization. -/
structure Grid (n : ℕ) [NeZero n] (x y : ℝ) (τ : Twist) where
  hx : 0 < x
  even : Even n
  z : Fin n → ℂ
  a : Fin n → ℂ
  r : Fin n → ℝ
  rpos : ∀ i,0 < r i
  frame : Frame z a
  twisted : ∀ i,z i^n = τ.sign
  dispersion : ∀ i,Shell (coupleX x hx) (coupleY y) (z i) (a i) (r i)
  char : Character τ z a

def lists (n : ℕ) := (List.finRange n).sublists'.toFinset

omit [NeZero n] in
theorem nil_mem_lists (n : ℕ) : [] ∈ lists n := by
  rw [lists,List.mem_toFinset,List.mem_sublists']
  exact List.nil_sublist _

omit [NeZero n] in
theorem lists_nodup {s : List (Fin n)} (hs : s ∈ lists n) : s.Nodup :=
  (List.mem_sublists'.mp (List.mem_toFinset.mp hs)).nodup (List.nodup_finRange n)

namespace Grid
variable (g : Grid n x y τ)

def vac := ground g.z g.a
def occ := sector (modes g.z g.a) g.vac
def mat := physical (coupleX x g.hx) (coupleY y) n
def scaled := ((lambda g.r:ℂ)⁻¹) • g.mat

theorem resolution : ∑ s ∈ lists n,g.occ s = 1 := by
  rw [lists,List.sum_toFinset _ (List.nodup_sublists'.mpr (List.nodup_finRange n))]
  exact g.frame.system.resolution (List.nodup_finRange n)

@[simp] theorem occ_nil : g.occ [] = g.vac := by simp [occ,sector]

theorem trace_vac : g.vac.trace = 1 :=
  g.frame.system.unit_tr (List.nodup_finRange n) (by simp)

theorem parity (s : List (Fin n)) :
    allFlip * g.occ s = (-τ.sign * (-1:ℂ)^s.length) • g.occ s :=
  (g.char.eigen g.even g.frame g.twisted s).1

theorem charge (s : List (Fin n)) (hs : Even s.length) :
    allFlip * g.occ s = (-τ.sign) • g.occ s := by rw [g.parity,hs.neg_one_pow,mul_one]

theorem momentum (s : List (Fin n)) (hs : Even s.length) :
    shift (finRotate n) * g.occ s = (s.map g.z).prod • g.occ s := by
  rw [←twisted_agrees τ (g.charge s hs)]
  exact (g.char.eigen g.even g.frame g.twisted s).2

theorem eigen (s : List (Fin n)) (hs : Even s.length) :
    g.mat * g.occ s = ((lambda g.r * (s.map g.r).prod : ℝ):ℂ) • g.occ s := by
  obtain ⟨b,hb⟩ := coupleX_half g.hx
  have h := g.dispersion
  rw [←hb] at h
  rw [mat,←hb]
  exact phys_eigen g.even g.frame g.twisted h g.rpos s (g.charge s hs)

theorem scaled_eigen (s : List (Fin n)) (hs : Even s.length) :
    g.scaled * g.occ s = ((s.map g.r).prod:ℂ) • g.occ s := by
  have hn := Complex.ofReal_ne_zero.mpr (lambda_pos g.rpos).ne'
  rw [scaled,smul_mul_assoc,g.eigen s hs,smul_smul,Complex.ofReal_mul,inv_mul_cancel_left₀ hn]

theorem scaled_pos (σ ρ : Row (Fin n)) :
    ∃ t : ℝ, 0 < t ∧ g.scaled σ ρ = t := by
  refine ⟨(lambda g.r)⁻¹*realEntry x y σ ρ,
    mul_pos (inv_pos.mpr (lambda_pos g.rpos)) (entry_pos g.hx y _ _),?_⟩
  rw [scaled,Matrix.smul_apply,mat,entry,smul_eq_mul,Complex.ofReal_mul,Complex.ofReal_inv]

theorem scaled_comm : allFlip * g.scaled = g.scaled * allFlip := by
  rw [scaled,mat,mul_smul_comm,smul_mul_assoc,physical_parity]

theorem rprod_bounds (h : ∀ i, g.r i < 1) (s : List (Fin n)) :
    0 < (s.map g.r).prod ∧ (s.map g.r).prod ≤ 1 ∧ (s ≠ [] → (s.map g.r).prod < 1) := by
  induction s with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons,List.prod_cons]
    have b : g.r i * (l.map g.r).prod < 1 :=
      lt_of_le_of_lt (mul_le_of_le_one_right (g.rpos i).le ih.2.1) (h i)
    exact ⟨mul_pos (g.rpos _) ih.1,b.le,fun _ => b⟩

variable (a : Grid n x y anti)

theorem even_limit (h : ∀ i,a.r i < 1) :
    Tendsto (fun m : ℕ => a.scaled^m * plate allFlip 1) atTop (𝓝 a.vac) := by
  let f (s : List (Fin n)) (m : ℕ) := a.scaled^m * (plate allFlip 1 * a.occ s)
  let v (s : List (Fin n)) := if s=[] then a.vac else (0 : Op (Row (Fin n)))
  have lim (s : List (Fin n)) : Tendsto (f s) atTop (𝓝 (v s)) := by
    rcases Nat.even_or_odd s.length with es|os
    · have hp : allFlip * a.occ s = (1:ℂ) • a.occ s := by
        simpa only [anti,neg_neg] using a.charge s es
      simp only [f,plate_same hp (by simp)]
      by_cases e : s=[]
      · subst s
        have k : (fun m : ℕ => a.scaled^m*a.occ []) = (fun _ => a.vac) := by
          funext m
          rw [pow_action (a.scaled_eigen [] es)]
          simp
        rw [k]
        exact tendsto_const_nhds
      · have b := a.rprod_bounds h s
        simpa only [v,e,ite_false] using pow_subdominant (a.scaled_eigen s es) b.1.le (b.2.2 e)
    · have hp : allFlip * a.occ s = (-(1:ℂ)) • a.occ s := by
        rw [a.parity,os.neg_one_pow]
        simp [anti]
      have ne : s ≠ [] := by rintro rfl; simp at os
      simp only [f,plate_opposite hp (by simp),mul_zero,v,ne,ite_false]
      exact tendsto_const_nhds
  have e : ∑ s ∈ lists n, v s = a.vac := by simp [v,nil_mem_lists]
  have k := tendsto_finsetSum (lists n) (fun s _ => lim s)
  rw [e] at k
  simpa only [f,←Finset.mul_sum,a.resolution,mul_one] using k

theorem full_limit (h : ∀ i,a.r i < 1) :
    Tendsto (fun m : ℕ => a.scaled^m) atTop (𝓝 a.vac) :=
  positive_limit (f:=flip (fun _ => true)) (Xs_inv _) a.scaled_comm a.scaled_pos (a.even_limit h)

end Grid

end
end LinIsing.UISDC.RealSpin.Spin
