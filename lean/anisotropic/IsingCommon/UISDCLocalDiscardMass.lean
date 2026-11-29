import IsingCommon.UISDCLocalPhysicalAllIndices
import IsingCommon.UISDCLocalWindowMass

/-! Manuscript 2302–2326 and 2545–2547. The low orders are counted on
the prescribed grid, and the unbounded high orders retain a summable
exponential factor. The final statement uses the complete integrated
residue of each actual physical order. -/
namespace LinIsing.UISDC.Negative
noncomputable section
open BoundaryJets.Tails
open Set Filter
open scoped Topology BigOperators Classical

def discardedModeMass {s : ℕ} (F : Family s) (η : Fin s→ℂ) (r σ θ : ℝ) (j : ℕ) := by
  classical
  exact ∑' k : ℕ, if middle θ (resonantParticle F.denominator k) j then 0
    else ‖truePoleCoefficient F η r σ j (resonantParticle F.denominator k-1)‖

theorem squared_envelope (C : ℝ) (j : ℕ) {N : ℝ} (_hN : 0<N) :
    2*(j:ℝ)*Real.log N-N^2*Real.log N/2+C*N^2+C*(j:ℝ)+C =
      envelopeExponent C j (N^2) := by
  unfold envelopeExponent
  rw [Real.log_pow]
  push_cast
  ring

theorem discarded_sum_bound {C : ℝ} (hC : 0<C) {p : ℕ} (hp : 0<p) :
    ∃ θ>0,θ≤1/16 ∧ ∀ᶠ j : ℕ in atTop,∀ f : ℕ→ℝ,(∀ k,0≤f k) →
      (∀ k,f k≤Real.exp (envelopeExponent C j ((resonantParticle p k:ℝ)^2))) →
      (∑' k : ℕ, if middle θ (resonantParticle p k) j then 0 else f k) ≤
        ((j:ℝ)+1+(∑' k : ℕ,Real.exp (-(k:ℝ))))*Real.exp (upperLogScale j-2*(j:ℝ)) := by
  classical
  obtain ⟨θ₀,hθ₀,_,hD⟩ := discard_exponents hC
  let θ := min θ₀ (1/16)
  have hθ : 0<θ := lt_min hθ₀ (by norm_num)
  have hθ₁ : θ≤1 := (min_le_right _ _).trans (by norm_num : (1/16:ℝ)≤1)
  have hL := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop 10
  refine ⟨θ,hθ,min_le_right _ _,?_⟩
  filter_upwards [hD,hL] with j hD hL f hf hupper
  let J : ℝ := j
  let L := Real.log J
  let X := J/L
  let P := Real.exp (upperLogScale j-2*J)
  let low := fun k : ℕ=>if k≤j then P else 0
  let high := fun k : ℕ=> P*Real.exp (-(k:ℝ))
  let out := fun k : ℕ=> if middle θ (resonantParticle p k) j then 0 else f k
  have hJ : 0<J := by dsimp only [J];exact_mod_cast (show 0<j by omega)
  have hLp : 0<L := by change (10:ℝ)≤L at hL;linarith
  have hX : 0<X := div_pos hJ hLp
  have hP : 0<P := Real.exp_pos _
  have hl0 (k : ℕ) : 0≤low k := by dsimp only [low];split_ifs <;> positivity
  have hh0 (k : ℕ) : 0≤high k := mul_nonneg hP.le (Real.exp_nonneg _)
  have hl : Summable low := summable_of_ne_finset_zero (s:=Finset.range (j+1)) (fun k hk=>by
    change (if k≤j then P else 0)=0
    exact ite_eq_right (fun h=>hk (Finset.mem_range.mpr (by omega))))
  have hh : Summable high := Real.summable_exp_neg_nat.mul_left P
  have hsumlow : ∑' k,low k=((j:ℝ)+1)*P := by
    rw [tsum_eq_sum (s:=Finset.range (j+1)) (fun k hk=>by
      change (if k≤j then P else 0)=0
      exact ite_eq_right (fun h=>hk (Finset.mem_range.mpr (by omega))))]
    calc
      _=∑ _k∈Finset.range (j+1),P := Finset.sum_congr rfl (fun k hk=>
        ite_eq_left (show k≤j by have := Finset.mem_range.mp hk;omega))
      _=_ := by simp
  have hbd (k : ℕ) : out k≤low k+high k := by
    let n := resonantParticle p k
    let N : ℝ := n
    have hnk : k≤n := by
      dsimp only [n,resonantParticle]
      exact (show k≤2*k+1 by omega).trans (Nat.le_mul_of_pos_left _ hp)
    have hn : 1≤N := by
      have hn' : 0<n := Nat.mul_pos hp (by omega : 0<2*k+1)
      change (1:ℝ)≤(n:ℝ)
      exact_mod_cast Nat.succ_le_of_lt hn'
    have hN2 : N≤N^2 := by nlinarith only [hn,sq_nonneg (N-1)]
    have hx1 : 1≤N^2 := hn.trans hN2
    have hkn : (k:ℝ)≤N^2 := (Nat.cast_le.mpr hnk).trans hN2
    by_cases hm : middle θ n j
    · rw [show out k=0 from ite_eq_left hm]
      exact add_nonneg (hl0 k) (hh0 k)
    rw [show out k=f k from ite_eq_right hm]
    by_cases hsmall : N^2<θ*X
    · have hx := hsmall.le.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hX.le)
      have hbound := (hupper k).trans (Real.exp_le_exp.mpr (hD.2.1 (N^2) hx1 hx))
      have hk : k≤j := by
        have hXJ : X≤J := div_le_self hJ.le (by change (10:ℝ)≤L at hL;linarith)
        exact Nat.cast_le.mp (show (k:ℝ)≤(j:ℝ) from hkn.trans (hsmall.le.trans ((mul_le_of_le_one_left hX.le hθ₁).trans hXJ)))
      have he : low k=P := ite_eq_left hk
      rw [he];exact hbound.trans (le_add_of_nonneg_right (hh0 k))
    · have hlarge : X/θ≤N^2 := by
        apply le_of_lt
        exact lt_of_not_ge (fun h=>hm ⟨le_of_not_gt hsmall,h⟩)
      have hx := (div_le_div_of_nonneg_left hX.le hθ (min_le_left _ _)).trans hlarge
      have hcost := hD.2.2 (N^2) hx
      have hk : (k:ℝ)≤N^2*L/10 := by
        change (10:ℝ)≤L at hL
        nlinarith only [hkn,mul_le_mul_of_nonneg_left hL (sq_nonneg N)]
      have hbound : f k≤high k := (hupper k).trans (by
        change Real.exp _≤Real.exp _*Real.exp _
        rw [←Real.exp_add]
        apply Real.exp_le_exp.mpr
        linarith only [hcost,hk])
      exact hbound.trans (le_add_of_nonneg_left (hl0 k))
  have ho0 (k : ℕ) : 0≤out k := by dsimp only [out];split_ifs <;> first | exact le_rfl | exact hf k
  have ho := (hl.add hh).of_nonneg_of_le ho0 hbd
  apply (ho.tsum_le_tsum hbd (hl.add hh)).trans_eq
  change (∑' k,(low k+high k))=_
  rw [hl.tsum_add hh,hsumlow,show (∑' k, high k)=P*∑' k : ℕ,Real.exp (-(k:ℝ)) from tsum_mul_left]
  ring

theorem discard_prefactor_absorbed :
    ∀ᶠ j : ℕ in atTop,(j:ℝ)+2+(∑' k : ℕ,Real.exp (-(k:ℝ)))≤Real.exp j := by
  let A := 2+(∑' k : ℕ,Real.exp (-(k:ℝ)))
  have hl := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop (max 4 (2*|A|))
  filter_upwards [hl] with j hj
  have h4 := (le_max_left _ _).trans hj
  have hA := (le_max_right _ _).trans hj
  have h := Real.add_one_le_exp ((j:ℝ)/2)
  have hpos : 0≤(j:ℝ)/2+1 := by positivity
  have hs := pow_le_pow_left₀ hpos h 2
  have hexp : (Real.exp ((j:ℝ)/2))^2=Real.exp j := by rw [pow_two,←Real.exp_add,add_halves]
  rw [hexp] at hs
  have ha : (j:ℝ)+A≤((j:ℝ)/2+1)^2 := by
    nlinarith only [sq_nonneg ((j:ℝ)-2),h4,hA,le_abs_self A]
  calc
    _=(j:ℝ)+A := by dsimp only [A];ring
    _≤_ := ha.trans hs

def originalPoleDecomposition {s : ℕ} (F : Family s) (η : Fin s→ℂ) (r σ : ℝ) : Prop :=
  ∀ j : ℕ,let n := resonantParticle F.denominator
    let A := fun k : ℕ=>truePoleCoefficient F η r σ j (n k-1)
    Summable (fun k=>‖A k‖) ∧ boundaryJet F η j=(∑' k,A k)+trueAnalyticRemainder F η r σ j ∧
      ∀ k : ℕ,let d := n k-1
        A k=∑ u∈(transferLiftIndices d).filter (fun u=>windingMass d u<σ),
          physicalWindingPole F η r σ j d u

theorem physical_discarded_modes {s : ℕ} {F : Family s} (hF : Admissible F) {η : Fin s→ℂ}
    (hη : η∈parameterSet F) :
    ∃ r>0,∃ K>0,∃ S>0,∀ σ∈Ioc (0:ℝ) S,selectedPoleOn F η r σ K ∧
      originalPoleDecomposition F η r σ ∧ ∃ θ>0,θ≤1/16 ∧ ∀ᶠ j : ℕ in atTop,
        discardedModeMass F η r σ θ j+‖trueAnalyticRemainder F η r σ j‖≤Real.exp (upperLogScale j-(j:ℝ)) := by
  obtain ⟨S₀,hS₀,r,hr,K,hK,hdec⟩ := physical_resonant_winding_formula hF hη
  obtain ⟨S₁,hS₁,hraw⟩ := all_index_physical_bound hF hη hK
  refine ⟨r,hr,K,hK,min S₀ S₁,lt_min hS₀ hS₁,?_⟩
  intro σ hσ
  obtain ⟨hsel,D,hD,hdec⟩ := hdec σ ⟨hσ.1,hσ.2.trans (min_le_left _ _)⟩
  obtain ⟨C,hC,hraw⟩ := hraw σ ⟨hσ.1,hσ.2.trans (min_le_right _ _)⟩
  let p := F.denominator
  let n := resonantParticle p
  have hp : 0<p := by have hh := hF.1;change 0<F.denominator;omega
  obtain ⟨θ,hθ,hθ₁,hw⟩ := discarded_sum_bound hC hp
  refine ⟨hsel,fun j=>⟨(hdec j).1,(hdec j).2.1,(hdec j).2.2.2⟩,θ,hθ,hθ₁,?_⟩
  filter_upwards [hw,analytic_remainder_discard hD,discard_prefactor_absorbed] with j hw hRD hKj
  let A := fun k : ℕ=>truePoleCoefficient F η r σ j (n k-1)
  let P := Real.exp (upperLogScale j-2*(j:ℝ))
  have upper (k : ℕ) : ‖A k‖≤Real.exp (envelopeExponent C j ((n k:ℝ)^2)) := by
    let m := n k
    let d := m-1
    have hm : 0<m := Nat.mul_pos hp (by omega : 0<2*k+1)
    have he : d+1=m := Nat.sub_add_cancel (Nat.succ_le_of_lt hm)
    have ho : Odd (d+1) := he.symm ▸ (show Odd m from resonant_odd hF.2.1 k)
    have hd : p∣d+1 := he.symm ▸ (show p∣m from dvd_mul_right p (2*k+1))
    have hmR : (0:ℝ)<m := by exact_mod_cast hm
    have hs := hraw r hsel d ho hd j
    rw [show ((d:ℝ)+1)=(m:ℝ) by exact_mod_cast he] at hs
    have hf := (hdec j).2.2.2 k
    change A k=∑ u∈(transferLiftIndices d).filter (fun u=>windingMass d u<σ),physicalWindingPole F η r σ j d u at hf
    rw [hf]
    exact (norm_sum_le _ _).trans (hs.trans_eq (congrArg Real.exp (squared_envelope C j hmR)))
  have hmass := hw (fun k=>‖A k‖) (fun _=>norm_nonneg _) upper
  have hrem : ‖trueAnalyticRemainder F η r σ j‖≤P :=
    (hdec j).2.2.1.trans (Real.exp_le_exp.mpr hRD)
  let G := ∑' k : ℕ,Real.exp (-(k:ℝ))
  change discardedModeMass F η r σ θ j≤((j:ℝ)+1+G)*P at hmass
  calc
    _≤((j:ℝ)+1+G)*P+P := add_le_add hmass hrem
    _=((j:ℝ)+2+G)*P := by ring
    _≤Real.exp j*P := mul_le_mul_of_nonneg_right hKj (Real.exp_nonneg _)
    _=Real.exp (upperLogScale j-(j:ℝ)) := by dsimp only [P];rw [←Real.exp_add];congr 1;ring

end
end LinIsing.UISDC.Negative
