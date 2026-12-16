import IsingCommon.RealOnShell
import IsingCommon.RealCharacters

/-! Sign of the physical vacuum eigenvalue. The symmetric transfer factors
as a Gram matrix on *each* twist, including the sector containing the
signed zero mode, so a squared trace identity suffices. -/
namespace LinIsing.UISDC.RealSpin.Spin
noncomputable section
open Matrix CAR Matching
open scoped Matrix
variable {Ω ι : Type*} [Fintype Ω] [DecidableEq Ω] {n : ℕ}

def Boost.double (u : Boost) : Boost := ⟨u.c,u.s,u.cs,u.star_c,u.star_s⟩

theorem boost_square (u : Boost) {A : Op Ω} (ha : A*A=1) :
    boost u.u u.v A * boost u.u u.v A = boost u.c u.s A := by
  rw [boost,boost,add_mul,mul_add,mul_add]
  simp only [smul_mul_assoc,mul_smul_comm,one_mul,mul_one,ha,smul_smul]
  rw [add_comm ((u.u*u.v) • A) _,add_add_add_comm,←add_smul,←add_smul]
  unfold Boost.c Boost.s
  rw [_root_.sq,_root_.sq,two_mul,add_mul,mul_comm u.v u.u]

theorem sweep_square (u : Boost) {E : ι → Op Ω} (hk : ∀ i,E i * E i = 1)
    (hc : ∀ i j,E i * E j = E j * E i) (l : List ι) :
    sweep l u.u u.v E * sweep l u.u u.v E = sweep l u.c u.s E := by
  induction l with
  | nil => simp [sweep]
  | cons i l ih =>
    have t : boost u.u u.v (E i) * sweep l u.u u.v E = sweep l u.u u.v E * boost u.u u.v (E i) :=
      sweep_comm _ _ (fun j _ => boost_comm _ _ (hc i j))
    change boost u.u u.v (E i) * sweep l u.u u.v E * (boost u.u u.v (E i) * sweep l u.u u.v E) =
      boost u.c u.s (E i) * sweep l u.c u.s E
    rw [mul_assoc,←mul_assoc (sweep _ _ _ _),←t,mul_assoc (boost _ _ _),ih,
      ←mul_assoc,boost_square u (hk i)]

theorem layer_square (x : Boost) (m : Matching (Fin n)) :
    x.layer m * x.layer m = x.double.layer m := sweep_square x m.square m.commute _

theorem gram (x y : Boost) (n : ℕ) (τ : Twist) :
    transfer x.double y n τ =
      y.layer (along n τ) * x.layer (across n) * (y.layer (along n τ) * x.layer (across n))ᴴ := by
  rw [transfer,Matrix.conjTranspose_mul,x.layer_adj,y.layer_adj,
    mul_assoc (y.layer _) (x.layer _) _,←mul_assoc (x.layer _),layer_square,mul_assoc]

omit [DecidableEq Ω] in
theorem projected_trace {P : Op Ω} (hp : P*P=P) (hs : Pᴴ=P) (A : Op Ω) :
    ∃ t : ℝ, 0 ≤ t ∧ (P*(A*Aᴴ)).trace = (t:ℂ) := by
  have h : (P*(A*Aᴴ)).trace = (P*A*(P*A)ᴴ).trace := by
    rw [Matrix.conjTranspose_mul,hs,←mul_assoc (P*A) Aᴴ,Matrix.trace_mul_comm _ P]
    simp only [←mul_assoc,hp]
  exact ⟨∑ i, ∑ j, ‖(P*A) i j‖^2, Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    sq_nonneg _, h.trans (trace_square _)⟩

def lambda (r : Fin n → ℝ) := (Real.sqrt ((List.finRange n).map r).prod)⁻¹

theorem lambda_pos {r : Fin n → ℝ} (hr : ∀ i,0 < r i) : 0 < lambda r :=
  inv_pos.mpr (Real.sqrt_pos.mpr (List.prod_pos (by
    intro x hx
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    exact hr i)))

theorem complex_prod {α : Type*} (l : List α) (r : α → ℝ) :
    ((l.map r).prod : ℂ) = (l.map fun i => (r i:ℂ)).prod := by
  induction l with
  | nil => simp
  | cons a l ih => rw [List.map_cons,List.prod_cons,Complex.ofReal_mul,ih,List.map_cons,List.prod_cons]

theorem lambda_unique {r : Fin n → ℝ} (hr : ∀ i,0 < r i)
    {t : ℝ} (ht : 0 ≤ t)
    (h : (t:ℂ)^2 * ((List.finRange n).map (fun i => (r i:ℂ))).prod = 1) : t = lambda r := by
  have hp : 0 < ((List.finRange n).map r).prod := List.prod_pos (by
    intro x hx
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    exact hr i)
  have e : t^2 * ((List.finRange n).map r).prod = 1 := by
    apply Complex.ofReal_injective
    simpa only [Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_one,complex_prod] using h
  apply (sq_eq_sq₀ ht (lambda_pos hr).le).mp
  rw [lambda,inv_pow,Real.sq_sqrt hp.le]
  exact eq_inv_of_mul_eq_one_left e

theorem shell_vacuum {x y : Boost} {z a : Fin n → ℂ} {τ : Twist} {r : Fin n → ℝ}
    (he : Even n) (f : Frame z a) (ht : ∀ i, z i^n = τ.sign)
    (h : ∀ i, Shell x.double y (z i) (a i) (r i)) (hr : ∀ i, 0 < r i) :
    (ground z a * transfer x.double y n τ).trace = (lambda r:ℂ) := by
  have hp (i) : 1+(r i:ℂ) ≠ 0 := by exact_mod_cast (add_pos one_pos (hr i)).ne'
  have hn := shell_normalization (r:=fun i => (r i:ℂ)) he f ht h hp
  have hl := List.nodup_finRange n
  obtain ⟨t,ht',e⟩ := projected_trace (P:=ground z a) (f.system.vac_idem hl) (f.system.vac_self hl)
    (y.layer (along n τ) * x.layer (across n))
  rw [←gram] at e
  rw [e] at hn ⊢
  exact congrArg Complex.ofReal (lambda_unique hr ht' hn)

end
end LinIsing.UISDC.RealSpin.Spin
