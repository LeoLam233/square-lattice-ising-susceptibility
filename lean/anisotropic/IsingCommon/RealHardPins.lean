import IsingCommon.RealTilt

/-! Positive hard pins can be added to any finite replicated interaction.
The likelihood of a finite all-plus event is at least 2^(-|S|). -/
namespace LinIsing.UISDC.RealSpin.Two
noncomputable section
open Replica BoundaryJets.Physical Graph IsingBulk.Anisotropic.PhysicalField
open scoped BigOperators

variable {V : Type} [Fintype V] [DecidableEq V] {A B H : Obs V}

theorem act_sum (F : Obs V) (hf : Positive F) : 0 ≤ ∑ σ, F σ := by
  have h := hf.1.sum_nonneg local_one local_pos
  rw [← (pack V).sum_comp (P F), Fintype.sum_prod_type] at h
  change 0 ≤ ∑ σ, ∑ τ, (F σ + F τ) at h
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, ← Finset.mul_sum] at h
  have hp : 0 < (Fintype.card (V → Bool) : ℝ) := by positivity
  exact nonneg_of_mul_nonneg_right (show 0 ≤ (Fintype.card (V → Bool) : ℝ) * ∑ σ, F σ by
    linarith only [h]) hp

theorem gks_one (hh : Positive H) (ha : Positive A) : 0 ≤ avg H A := by
  rw [avg_eq]
  exact div_nonneg (act_sum _ (hh.exp.mul ha)) (partition_pos _).le

theorem avg_const (H : Obs V) (c : ℝ) : avg H (fun _ => c) = c := by
  simp only [avg, mean, ← Finset.sum_mul, norm_weight, one_mul]

theorem avg_add' (H A B : Obs V) : avg H (fun σ => A σ+B σ) = avg H A + avg H B :=
  Replica.avg_add _ A B

theorem avg_scale (H A : Obs V) (c : ℝ) :
    avg H (fun σ => c * A σ) = c * avg H A := by
  simp only [avg, mean, Finset.mul_sum, mul_left_comm]

omit [Fintype V] [DecidableEq V] in
theorem pin_empty : pin (∅ : Finset V) = fun _ => 1 := by funext σ; simp [pin]

theorem pin_lower (hh : Positive H) (S : Finset V) :
    (1/2:ℝ)^S.card ≤ avg H (pin S) := by
  induction S using Finset.induction_on with
  | empty => simp [pin_empty,avg_const]
  | @insert i S hi ih =>
    have e : pin (insert i S) = fun σ => (1/2:ℝ) * (pin S σ + pin S σ * sgn σ i) := by
      funext σ
      rw [pin, Finset.prod_insert hi]
      unfold pin
      ring
    rw [Finset.card_insert_of_notMem hi, pow_succ, e, avg_scale, avg_add']
    linarith only [ih, gks_one hh ((pin_positive S).mul (Positive.spin i))]

theorem pin_nonneg (S : Finset V) (σ : V → Bool) : 0 ≤ pin S σ := by
  rw [pin_eq]
  split <;> norm_num

theorem pin_le (S : Finset V) (σ : V → Bool) : pin S σ ≤ 1 := by
  rw [pin_eq]
  split <;> norm_num

theorem pin_fuse {S T : Finset V} (h : S ⊆ T) (σ : V → Bool) :
    pin S σ * pin T σ = pin T σ := by
  rw [pin_eq, pin_eq]
  split_ifs with h₁ h₂ h₃
  · norm_num
  · norm_num
  · exact (h₁ (fun i hi => h₃ i (h hi))).elim
  · norm_num

def twin (F : Obs V) (s : V → Row) := F (fun i => (s i).1) * F (fun i => (s i).2)

theorem twin_pin (S : Finset V) : Acts Local (twin (pin S)) := by
  induction S using Finset.induction_on with
  | empty =>
    rw [pin_empty]
    unfold twin
    simpa only [one_mul] using (Acts.const (V:=V) (L:=Local) zero_le_one)
  | @insert i S hi ih =>
    have e : twin (pin (insert i S)) = fun s =>
        ((1/8:ℝ) * X (s i)^2 + (1/4:ℝ) * X (s i)) * twin (pin S) s := by
      funext s
      have f (u v : Bool) :
          ((1+Four.b u)*(1/2:ℝ)) * ((1+Four.b v)*(1/2:ℝ)) =
            (1/8:ℝ)*X (u,v)^2+(1/4:ℝ)*X (u,v) := by
        cases u <;> cases v <;> norm_num [Four.b,X]
      rw [← show (1 + Four.b (s i).1)*(1/2:ℝ) * ((1+Four.b (s i).2)*(1/2:ℝ)) =
          (1/8:ℝ)*X (s i)^2+(1/4:ℝ)*X (s i) from f _ _]
      simp only [twin, pin, Finset.prod_insert hi, sgn, Four.b]
      ring!
    rw [e]
    exact (((Acts.const (by norm_num : (0:ℝ) ≤ 1/8)).mul ((localX i).pow 2)).add
      ((Acts.const (by norm_num : (0:ℝ) ≤ 1/4)).mul (localX i))).mul ih

theorem pinned_inequality (hh : Positive H) (ha : Positive A) (hb : Positive B) (S : Finset V) :
    0 ≤ numerator H (pin S) * numerator H (fun σ => A σ * B σ * pin S σ) -
      numerator H (fun σ => A σ * pin S σ) * numerator H (fun σ => B σ * pin S σ) := by
  have h := (((hh.1.exp).mul (twin_pin S)).mul (ha.2.mul hb.2)).sum_nonneg local_one local_pos
  rw [← (pack V).sum_comp _, Fintype.sum_prod_type] at h
  let p := fun σ => Real.exp (H σ) * pin S σ
  let f := fun σ τ => p σ * p τ * ((A σ-A τ)*(B σ-B τ))
  have hs : 0 ≤ ∑ σ, ∑ τ, f σ τ := by
    unfold f p
    simp only [P, twin, M, pack, Equiv.coe_fn_mk, Real.exp_add] at h
    simpa only [mul_left_comm, mul_comm, mul_assoc] using h
  have e :
      2 * (numerator H (pin S) * numerator H (fun σ => A σ * B σ * pin S σ) -
      numerator H (fun σ => A σ * pin S σ) * numerator H (fun σ => B σ * pin S σ)) =
      ∑ σ, ∑ τ, f σ τ := by
    let u := numerator H (pin S)
    let r := numerator H (fun σ => A σ * B σ * pin S σ)
    let a := numerator H (fun σ => A σ * pin S σ)
    let b := numerator H (fun σ => B σ * pin S σ)
    change 2 * (u*r-a*b) = _
    rw [show 2 * (u*r-a*b) = u*r+r*u-a*b-b*a by ring]
    simp only [u,r,a,b,numerator,Finset.sum_mul,Finset.mul_sum,← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro σ _
    apply Finset.sum_congr rfl
    intro τ _
    dsimp only [f,p]
    ring
  linarith only [e,hs]

theorem numerator_pin_pos (H : Obs V) (S : Finset V) : 0 < numerator H (pin S) := by
  have h := pin_avg_pos H S
  rw [avg_eq, lt_div_iff₀ (partition_pos H), zero_mul] at h
  exact h

theorem pin_mono (hh : Positive H) (ha : Positive A) {S T : Finset V} (h : S ⊆ T) :
    tilted H (pin S) A ≤ tilted H (pin T) A := by
  rw [tilted_eq, tilted_eq, div_le_div_iff₀ (numerator_pin_pos H S) (numerator_pin_pos H T)]
  have g := pinned_inequality hh ha (pin_positive T) S
  have e (σ : V → Bool) : pin T σ * pin S σ = pin T σ := by rw [mul_comm, pin_fuse h]
  simp only [mul_assoc, e] at g
  rw [mul_comm _ (numerator H (pin S))]
  exact sub_nonneg.mp g

end
end LinIsing.UISDC.RealSpin.Two
