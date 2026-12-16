import IsingCommon.RealPositiveEntries
import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.SpecificLimits.Basic

/-! A finite-row argument removing the odd charge sector from a long
periodic cylinder. It does not presuppose a Perron–Frobenius result. -/
namespace LinIsing.UISDC.RealSpin.Spin
noncomputable section
open Matrix CAR Filter
open scoped Matrix BigOperators Topology
variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

def Dominates (V U : Op Ω) (c : ℝ) : Prop :=
  ∀ i j, ∃ a : ℝ, 0 ≤ a ∧ V i j = a ∧ ‖U i j‖ ≤ c*a

variable {V U V' U' : Op Ω} {c d : ℝ}

omit [Fintype Ω] [DecidableEq Ω] in
theorem Dominates.norm (h : Dominates V U c) (i j : Ω) :
    ‖U i j‖ ≤ c * ‖V i j‖ := by
  obtain ⟨a,ha,hv,hu⟩ := h i j
  rwa [hv,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ha]

omit [DecidableEq Ω] in
theorem Dominates.mul (h : Dominates V U c) (h' : Dominates V' U' d) (hc : 0 ≤ c) :
    Dominates (V * V') (U * U') (c*d) := by
  intro i j
  choose a ha ea ua using fun k => h i k
  choose b hb eb ub using fun k => h' k j
  refine ⟨∑ k, a k*b k, Finset.sum_nonneg fun k _ => mul_nonneg (ha k) (hb k), ?_, ?_⟩
  · simp only [Matrix.mul_apply,ea,eb,Complex.ofReal_sum,Complex.ofReal_mul]
  · rw [Matrix.mul_apply, Finset.mul_sum]
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro k _
    rw [norm_mul,mul_mul_mul_comm]
    exact mul_le_mul (ua k) (ub k) (norm_nonneg _) (mul_nonneg hc (ha k))

theorem Dominates.pow (h : Dominates V U c) (hc : 0 ≤ c) (n : ℕ) :
    Dominates (V ^ n) (U ^ n) (c^n) := by
  induction n with
  | zero =>
    simp only [pow_zero]
    intro i j
    by_cases e : i=j
    · subst j
      exact ⟨1,by norm_num,by simp,by simp⟩
    · exact ⟨0,le_rfl,by simp [e],by simp [e]⟩
  | succ n ih =>
    rw [pow_succ',pow_succ',pow_succ']
    exact h.mul ih hc

omit [Fintype Ω] [DecidableEq Ω] in
theorem op_tendsto {ι : Type*} {f : ι → Op Ω} {l : Filter ι} {P : Op Ω} :
    Tendsto f l (𝓝 P) ↔ ∀ i j,Tendsto (fun k => f k i j) l (𝓝 (P i j)) :=
  tendsto_pi_nhds.trans (forall_congr' fun _ => tendsto_pi_nhds)

theorem Dominates.vanish (h : Dominates V U c) (hc : 0 ≤ c) (hd : c < 1) {P : Op Ω}
    (hv : Tendsto (fun n : ℕ => V^n) atTop (𝓝 P)) :
    Tendsto (fun n : ℕ => U^n) atTop (𝓝 0) := by
  apply op_tendsto.mpr
  intro i j
  have t := (tendsto_pow_atTop_nhds_zero_of_lt_one hc hd).mul ((op_tendsto.mp hv i j).norm)
  rw [zero_mul] at t
  exact squeeze_zero_norm (fun n => (h.pow hc n).norm i j) t

theorem strict_ratio [Nonempty Ω] {T : Op Ω} {f : Ω → Ω}
    (ht : ∀ i j, ∃ a : ℝ, 0 < a ∧ T i j = a) :
    ∃ c : ℝ,0 ≤ c ∧ c < 1 ∧ Dominates (plate (perm f) 1 * T) (plate (perm f) (-1) * T) c := by
  choose t hp h using ht
  let r (p : Ω × Ω) := |t p.1 p.2 - t (f p.1) p.2|/(t p.1 p.2+t (f p.1) p.2)
  obtain ⟨p,_,hm⟩ := Finset.exists_max_image Finset.univ r Finset.univ_nonempty
  refine ⟨r p,div_nonneg (abs_nonneg _) (add_pos (hp _ _) (hp _ _)).le,?_,?_⟩
  · unfold r
    apply (div_lt_one (add_pos (hp _ _) (hp _ _))).mpr
    exact abs_lt.mpr ⟨by linarith [hp p.1 p.2],by linarith [hp (f p.1) p.2]⟩
  · intro i j
    have e := (div_le_iff₀ (add_pos (hp i j) (hp (f i) j))).mp (hm (i,j) (Finset.mem_univ _))
    refine ⟨(t i j+t (f i) j)/2, (half_pos (add_pos (hp _ _) (hp _ _))).le,?_,?_⟩
    · simp only [plate,one_smul,smul_mul_assoc,add_mul,one_mul,Matrix.smul_apply,Matrix.add_apply,
        perm_mul,h,smul_eq_mul,Complex.ofReal_div,Complex.ofReal_add,Complex.ofReal_ofNat]
      ring
    · have k : (plate (perm f) (-1) * T) i j = (((t i j-t (f i) j)/2 : ℝ):ℂ) := by
        simp only [plate,neg_one_smul,smul_mul_assoc,add_mul,one_mul,neg_mul,Matrix.smul_apply,
          Matrix.add_apply,Matrix.neg_apply,perm_mul,h,smul_eq_mul,Complex.ofReal_div,
          Complex.ofReal_sub,Complex.ofReal_ofNat]
        ring
      rw [k,Complex.norm_real,Real.norm_eq_abs,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
      linarith

end
end LinIsing.UISDC.RealSpin.Spin
