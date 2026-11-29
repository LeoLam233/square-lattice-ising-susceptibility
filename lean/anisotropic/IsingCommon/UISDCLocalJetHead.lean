import IsingCommon.UISDCLocalCompleteMiddle

/-! Triangle inequalities on the original absolutely convergent grid,
with either its whole retained head or one designated term removed.
Manuscript lines 2544–2547, 2563–2566, and 2613–2623. -/
namespace LinIsing.UISDC.Negative
noncomputable section
open Set Filter
open scoped Topology BigOperators Classical

def retainedCount (θ : ℝ) (j : ℕ) := ⌈Real.sqrt (((j:ℝ)/Real.log j)/θ)⌉₊+1

theorem retained_grid_index {p k j : ℕ} (hp : 0<p) {θ : ℝ}
    (h : middle θ (resonantParticle p k) j) : k<retainedCount θ j := by
  have hn : k≤resonantParticle p k := (show k≤2*k+1 by omega).trans (Nat.le_mul_of_pos_left _ hp)
  have hR := (Real.le_sqrt_of_sq_le h.2).trans (Nat.le_ceil _)
  have hk := (Nat.cast_le (α:=ℝ)).mp ((Nat.cast_le.mpr hn).trans hR)
  unfold retainedCount
  omega

theorem retained_grid_mass {p j : ℕ} (hp : 0<p) {θ : ℝ} (M : ℕ→ℂ) (drop : ℕ→Prop)
    [DecidablePred drop] :
    let w := fun k : ℕ=>if ¬drop k ∧ middle θ (resonantParticle p k) j then ‖M k‖ else 0
    Summable w ∧ ∑' k,w k=∑ k∈Finset.range (retainedCount θ j),w k := by
  classical
  let w := fun k : ℕ=>if ¬drop k ∧ middle θ (resonantParticle p k) j then ‖M k‖ else 0
  have hs (k : ℕ) (h : k∉Finset.range (retainedCount θ j)) : w k=0 :=
    ite_eq_right (fun hh=>h (Finset.mem_range.mpr (retained_grid_index hp hh.2)))
  exact ⟨summable_of_ne_finset_zero hs,tsum_eq_sum hs⟩

theorem retained_and_discarded_bound {p j : ℕ} (hp : 0<p) {θ e : ℝ} (_he : 0≤e)
    (A M : ℕ→ℂ) (hA : Summable (fun k=>‖A k‖)) (drop : ℕ→Prop) [DecidablePred drop]
    (happrox : ∀ k,middle θ (resonantParticle p k) j → ‖A k-M k‖≤e*‖M k‖) :
    ‖∑' k : ℕ,if drop k then 0 else A k‖ ≤
      (1+e)*(∑' k : ℕ,if ¬drop k ∧ middle θ (resonantParticle p k) j then ‖M k‖ else 0)+
      (∑' k : ℕ,if middle θ (resonantParticle p k) j then 0 else ‖A k‖) := by
  classical
  let mid := fun k : ℕ=>middle θ (resonantParticle p k) j
  let u := fun k : ℕ=>if drop k then 0 else A k
  let v := fun k : ℕ=>if ¬drop k ∧ mid k then ‖M k‖ else 0
  let w := fun k : ℕ=>if mid k then 0 else ‖A k‖
  have h₁ (k : ℕ) : ‖u k‖≤‖A k‖ := by dsimp only [u];split_ifs <;> simp
  have h₂ (k : ℕ) : 0≤w k := by dsimp only [w];split_ifs <;> simp
  have h₃ (k : ℕ) : w k≤‖A k‖ := by dsimp only [w];split_ifs <;> simp
  have hu := hA.of_nonneg_of_le (fun _=>norm_nonneg _) h₁
  have hv := (retained_grid_mass hp (θ:=θ) (j:=j) M drop).1
  change Summable v at hv
  have hw := hA.of_nonneg_of_le h₂ h₃
  have hmaj (k : ℕ) : ‖u k‖≤(1+e)*v k+w k := by
    by_cases hd : drop k
    · have hv0 : v k=0 := ite_eq_right (fun h=>h.1 hd)
      rw [show u k=0 from ite_eq_left hd,norm_zero,hv0,mul_zero,zero_add]
      exact h₂ k
    by_cases hm : mid k
    · change ‖(if drop k then 0 else A k)‖≤(1+e)*(if ¬drop k ∧ mid k then ‖M k‖ else 0)+(if mid k then 0 else ‖A k‖)
      rw [ite_eq_right hd,ite_eq_left ⟨hd,hm⟩,ite_eq_left hm,add_zero]
      calc
        ‖A k‖=‖(A k-M k)+M k‖ := by rw [sub_add_cancel]
        _≤‖A k-M k‖+‖M k‖ := norm_add_le _ _
        _≤e*‖M k‖+‖M k‖ := add_le_add (happrox k hm) le_rfl
        _=_ := by ring
    · dsimp only [u,v,w]
      rw [ite_eq_right hd,ite_eq_right (fun h=>hm h.2),ite_eq_right hm,mul_zero,zero_add]
  have hsum := hu.tsum_le_tsum hmaj ((hv.mul_left (1+e)).add hw)
  change ‖∑' k,u k‖≤(1+e)*(∑' k,v k)+∑' k,w k
  exact (norm_tsum_le_tsum_norm hu).trans (hsum.trans_eq (by rw [(hv.mul_left (1+e)).tsum_add hw,tsum_mul_left]))

theorem other_models_on_grid {s : ℕ} {F : Family s} (hF : Admissible F) (η : Fin s→ℂ)
    (θ : ℝ) (i j : ℕ) :
    let n := resonantParticle F.denominator
    (∑' k : ℕ,if k≠i ∧ middle θ (n k) j then ‖model F η (n k) j‖ else 0)=
      otherMiddleMass F η θ (n i) j := by
  classical
  let p := F.denominator
  let n := resonantParticle p
  let w := fun m : ℕ=>if m≠n i ∧ Odd m ∧ p∣m ∧ middle θ m j then ‖model F η m j‖ else 0
  have hp : 0<p := by have hh := hF.1;change 0<F.denominator;omega
  have hn := (resonant_strict hp).injective
  have he (k : ℕ) : (if k≠i ∧ middle θ (n k) j then ‖model F η (n k) j‖ else 0)=w (n k) := by
    have ho : Odd (n k) := resonant_odd hF.2.1 k
    have hd : p∣n k := dvd_mul_right _ _
    have hneq : (n k≠n i) ↔ k≠i := hn.ne_iff
    simp only [w,ho,hd,true_and,hneq]
  calc
    _=∑' k,w (n k) := tsum_congr he
    _=(∑' m,w m) := by
      apply hn.tsum_eq
      intro m h
      by_contra hm
      apply h
      apply ite_eq_right
      intro H
      obtain ⟨k,hk⟩ := all_odd_multiples H.2.1 H.2.2.1
      exact hm ⟨k,hk.symm⟩
    _=_ := rfl

theorem whole_jet_comparison {s : ℕ} {F : Family s} (hF : Admissible F) (η : Fin s→ℂ)
    {r σ θ e : ℝ} (he : 0≤e) (j i : ℕ) (dec : originalPoleDecomposition F η r σ)
    (H : ∀ k : ℕ,let n := resonantParticle F.denominator k
      middle θ n j → ‖truePoleCoefficient F η r σ j (n-1)-model F η n j‖≤e*‖model F η n j‖)
    (hm : middle θ (resonantParticle F.denominator i) j) :
    let n := resonantParticle F.denominator i
    ‖boundaryJet F η j-model F η n j‖≤e*‖model F η n j‖+
      (1+e)*otherMiddleMass F η θ n j+
      (discardedModeMass F η r σ θ j+‖trueAnalyticRemainder F η r σ j‖) := by
  classical
  let p := F.denominator
  let n := resonantParticle p
  let A := fun k : ℕ=>truePoleCoefficient F η r σ j (n k-1)
  let M := fun k : ℕ=>model F η (n k) j
  let R := trueAnalyticRemainder F η r σ j
  let U := ∑' k : ℕ,if k=i then 0 else A k
  have hp : 0<p := by have hh := hF.1;change 0<F.denominator;omega
  obtain ⟨hs,ha,_⟩ := dec j
  have hsplit := hs.of_norm.tsum_eq_add_tsum_ite i
  have hU := retained_and_discarded_bound hp he A M hs (fun k=>k=i) H
  change ‖U‖≤(1+e)*(∑' k : ℕ,if k≠i ∧ middle θ (n k) j then ‖model F η (n k) j‖ else 0)+discardedModeMass F η r σ θ j at hU
  rw [other_models_on_grid hF η θ i j] at hU
  have hj : boundaryJet F η j-M i=(A i-M i)+U+R := by
    rw [ha,hsplit]
    change A i+U+R-M i=(A i-M i)+U+R
    abel
  change ‖boundaryJet F η j-M i‖≤_
  rw [hj]
  have hnorm := (norm_add_le ((A i-M i)+U) R).trans (add_le_add (norm_add_le (A i-M i) U) le_rfl)
  exact hnorm.trans (by linarith only [H i hm,hU])

end
end LinIsing.UISDC.Negative
