import IsingCommon.UISDCLocalUniformWinding
import IsingCommon.UISDCLocalDiscardMass

/-! Uniform saddle bounds on parameter families.  The bounded central
logarithmic constants are selected before the parameter and the order.
Small and large modes are the complementary physical winding integrals. -/
namespace LinIsing.UISDC.Negative
noncomputable section
open BoundaryJets.Tails
open Set Filter Complex Metric MeasureTheory Real BoundaryJets.Tails
open scoped Topology BigOperators

theorem compact_neutral_expansion_cost {s : ℕ} {F : Family s} (hF : Admissible F) :
    ∃ C>0,∀ᶠ n : ℕ in atTop,∀ η∈parameterSet F,Odd n → ∀ j : ℕ,0<j → 2*integerShape n≤j →
      let N : ℝ := n
      let J : ℝ := j
      |Real.log (neutralModel F η n j)-logModelLeading (centerConstant F η) N J|≤
        C*(N*Real.log N+N^4/J+J/N^2) := by
  obtain ⟨D,hD,hD'⟩ := factorial_product_stirling
  obtain ⟨U,hU,hU₁⟩ := uniform_center_constants hF
  let C := 2*D+|Real.log Real.pi|+U+6
  have hC : 0<C := by dsimp only [C];positivity
  have hL := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_ge_atTop (2:ℕ),hL.eventually_ge_atTop 1] with n hn hln
  intro η hη ho j hj haj
  let a := neutralLogConstant ‖F.chart 0 η‖ (Real.sin (phase F))
  have hUa : |a|≤U := (hU₁ η hη).2.2.2
  let N : ℝ := n
  let J : ℝ := j
  have hN : 2≤N := by dsimp only [N];exact_mod_cast hn
  have hJ : 0<J := by dsimp only [J];exact_mod_cast hj
  have hN' : 0<N := by linarith
  have hlnN : 1≤Real.log N := hln
  have hJ₁ : 1≤J := by dsimp only [J];exact_mod_cast hj
  have hlnJ := Real.log_nonneg hJ₁
  have hin := odd_integer_shape ho
  have haJ : 2*alpha n≤J := by dsimp only [J];rw [←hin];exact_mod_cast haj
  have ha : 0≤alpha n := hin ▸ Nat.cast_nonneg (integerShape n)
  have hc : alpha n<J+1 := by linarith only [haJ,hJ,ha]
  have hf : |factorialError n|≤D*(N+2) := hD' n hn
  have hg := integer_gamma_cost hj haj
  rw [hin] at hg
  change |gammaError n j|≤2*(alpha n)^2/J at hg
  have hsq : 2*(alpha n)^2≤N^4 := by
    change 2*((N^2-1)/2)^2≤N^4
    nlinarith only [sq_nonneg (N^2),show 1≤N^2 by nlinarith only [hN,sq_nonneg (N-1)]]
  have hg' := hg.trans (div_le_div_of_nonneg_right hsq hJ.le)
  have hNl : N≤N*Real.log N := le_mul_of_one_le_right hN'.le hlnN
  have hLg : Real.log N≤N := (Real.log_le_sub_one_of_pos hN').trans (sub_le_self _ zero_le_one)
  have hJln : Real.log J≤2*Real.log N+J/N^2 := by
    have h := Real.log_le_sub_one_of_pos (div_pos hJ (sq_pos_of_pos hN'))
    rw [Real.log_div hJ.ne' (pow_ne_zero _ hN'.ne'),Real.log_pow] at h
    push_cast at h
    linarith
  have hPi : |(N-1)/2*Real.log Real.pi|≤|Real.log Real.pi| *N := by
    rw [abs_mul,abs_of_nonneg (by linarith : 0≤(N-1)/2)]
    simpa only [mul_comm] using mul_le_mul_of_nonneg_right (by linarith : (N-1)/2≤N) (abs_nonneg (Real.log Real.pi))
  have he := neutral_log_expansion hF hη (by omega : 0<n) j hc
  dsimp only at he ⊢
  rw [he]
  have bb : |factorialError n+gammaError n j+Real.log N+Real.log J/2-(N-1)/2*Real.log Real.pi+a|≤
      D*(N+2)+N^4/J+Real.log N+Real.log J/2+|Real.log Real.pi| *N+|a| := by
    have h₁ := (abs_add_le (factorialError n) (gammaError n j)).trans (add_le_add hf hg')
    have h₂ := (abs_add_le _ (Real.log N)).trans (add_le_add h₁ (le_of_eq (abs_of_nonneg (zero_le_one.trans hlnN))))
    have h₃ := (abs_add_le _ (Real.log J/2)).trans (add_le_add h₂ (le_of_eq (abs_of_nonneg (div_nonneg hlnJ (by norm_num)))))
    have h₄ := (abs_add_le _ (-((N-1)/2*Real.log Real.pi))).trans (add_le_add h₃ ((abs_neg _).le.trans hPi))
    simpa only [sub_eq_add_neg] using (abs_add_le _ a).trans (add_le_add h₄ (le_refl |a|))
  apply bb.trans
  let Z := N*Real.log N+N^4/J+J/N^2
  have hpos₁ : 0≤N^4/J := div_nonneg (by positivity) hJ.le
  have hpos₂ : 0≤J/N^2 := div_nonneg hJ.le (sq_nonneg N)
  have hNZ : N≤Z := hNl.trans (by dsimp only [Z];linarith)
  have h1Z : 1≤Z := by linarith only [hNZ,hN]
  have hD2 := mul_le_mul_of_nonneg_left (by linarith only [hNZ,hN] : N+2≤2*Z) hD.le
  have hpZ := mul_le_mul_of_nonneg_left hNZ (abs_nonneg (Real.log Real.pi))
  have haZ := le_mul_of_one_le_right (abs_nonneg a) h1Z
  have haU := mul_le_mul_of_nonneg_right hUa (zero_le_one.trans h1Z)
  change _≤C*Z
  dsimp only [C,Z] at *
  nlinarith only [hD2,hpZ,haZ,haU,hLg,hJln,hNl,hpos₁,hpos₂,hN]

theorem compact_neutral_middle_cost {s : ℕ} {F : Family s} (hF : Admissible F) {θ e : ℝ} (hθ : 0<θ) (he : 0<e) :
    ∀ᶠ j : ℕ in atTop,1<j ∧ ∀ η∈parameterSet F,∀ n : ℕ,Odd n → middle θ n j →
      let N : ℝ := n
      let J : ℝ := j
      |Real.log (neutralModel F η n j)-logModelLeading (centerConstant F η) N J|+
          |centerConstant F η| *N^2≤e*J := by
  obtain ⟨C,hC,h⟩ := compact_neutral_expansion_cost hF
  obtain ⟨M,hM⟩ := eventually_atTop.mp h
  obtain ⟨U,hU,hU₁⟩ := uniform_center_constants hF
  let D := C+U+1
  have hD : 0<D := by dsimp only [D];positivity
  filter_upwards [full_middle_cost hθ (div_pos he hD) (max 1 M)] with j hJ
  refine ⟨hJ.1,?_⟩
  intro η hη n ho hm
  let c := centerConstant F η
  have hcU : |c|≤U := (hU₁ η hη).2.2.1
  let N : ℝ := n
  let J : ℝ := j
  let S := N*Real.log N+N^4/J+J/N^2
  obtain ⟨hn,haj,hcost⟩ := hJ.2 n hm
  have hNr : 1≤N := by dsimp only [N];exact_mod_cast (le_max_left 1 M).trans hn
  have hJr : 0<J := by dsimp only [J];exact_mod_cast (show 0<j from lt_trans zero_lt_one hJ.1)
  have hS : 0≤S := add_nonneg (add_nonneg (mul_nonneg (zero_le_one.trans hNr) (Real.log_nonneg hNr))
    (div_nonneg (by positivity) hJr.le)) (div_nonneg hJr.le (sq_nonneg N))
  have hsumm : N^2+S≤e/D*J := by
    change N^2+N*Real.log N+N^4/J+J/N^2≤e/D*J at hcost
    dsimp only [S];linarith only [hcost]
  have hm₀ := hM n ((le_max_right _ _).trans hn) η hη ho j (by omega) haj
  have h := mul_le_mul_of_nonneg_left hsumm hD.le
  rw [←mul_assoc,show D*(e/D)=e by field_simp] at h
  change |Real.log (neutralModel F η n j)-logModelLeading c N J|≤C*S at hm₀
  dsimp only [D] at h
  change |Real.log (neutralModel F η n j)-logModelLeading c N J|+|c| *N^2≤_
  nlinarith only [h,hm₀,mul_nonneg hC.le (sq_nonneg N),mul_nonneg hU.le hS,
    mul_le_mul_of_nonneg_right hcU (sq_nonneg N),hS,sq_nonneg N]


theorem compact_neutral_model_upper {s : ℕ} {F : Family s} (hF : Admissible F) {θ e : ℝ} (hθ : 0<θ) (he : 0<e) :
    ∀ᶠ j : ℕ in atTop,∀ η∈parameterSet F,∀ n : ℕ,Odd n → middle θ n j →
      neutralModel F η n j≤Real.exp (upperLogScale j+e*(j:ℝ)) := by
  filter_upwards [compact_neutral_middle_cost hF hθ he] with j h η hη n ho hm
  have hn : 0<n := Nat.pos_of_ne_zero (by intro hh;subst n;simp at ho)
  have hN : 0<(n:ℝ) := by exact_mod_cast hn
  rcases le_or_gt (neutralModel F η n j) 0 with hzero|hp
  · exact hzero.trans (Real.exp_pos _).le
  have h₁ := h.2 η hη n ho hm
  have h₂ := leading_model_envelope (centerConstant F η) h.1 hN
  rw [←Real.exp_log hp]
  apply Real.exp_le_exp.mpr
  linarith only [h₁,h₂,le_abs_self (Real.log (neutralModel F η n j)-logModelLeading (centerConstant F η) (n:ℝ) j),
    mul_le_mul_of_nonneg_right (le_abs_self (centerConstant F η)) (sq_nonneg (n:ℝ))]


theorem uniform_resonant_winding_formula {s : ℕ} {F : Family s} (hF : Admissible F)
    {V : Set (Fin s→ℂ)} (hV : IsCompact V) (hsub : V⊆parameterSet F) :
    ∃ σ₀>0,∃ r>0,∃ K>0,∀ σ∈Ioc (0:ℝ) σ₀,∃ D>0,∀ η∈V,selectedPoleOn F η r σ K ∧ ∀ j : ℕ,
      let A := fun k : ℕ=>truePoleCoefficient F η r σ j (resonantParticle F.denominator k-1)
      let R := trueAnalyticRemainder F η r σ j
      Summable (fun k=>‖A k‖) ∧ boundaryJet F η j=(∑' k,A k)+R ∧
      ‖R‖≤Real.exp (((j:ℝ)/2)*Real.log (j+2)+D*(j:ℝ)+D) ∧
      ∀ k : ℕ,let d := resonantParticle F.denominator k-1
        A k=∑ u∈(transferLiftIndices d).filter (fun u=>windingMass d u<σ),physicalWindingPole F η r σ j d u := by
  obtain ⟨S,hS,r,hr,K,hK,H⟩ := uniform_full_pole_expansion hF hV hsub
  refine ⟨min S (Real.pi^2),lt_min hS (sq_pos_of_pos Real.pi_pos),r,hr,K,hK,?_⟩
  intro σ hσ
  obtain ⟨a,ha,A,hA,κ,hκ,C,hC,D,hD,HH⟩ := H σ ⟨hσ.1,hσ.2.trans (min_le_left _ _)⟩
  have hπ := hσ.2.trans (min_le_right _ _)
  refine ⟨D,hD,?_⟩
  intro η hη
  obtain ⟨hsel,h⟩ := HH η hη
  refine ⟨hsel,?_⟩
  intro j
  obtain ⟨hint,hp,_,hdecomp,hh,he⟩ := h j
  let p := F.denominator
  let index := resonantHalfIndex p
  have hodd : Odd p := hF.2.1
  have hdim (k : ℕ) : 2*index k=resonantParticle p k-1 := by
    have H := resonant_half_index hodd k
    change 2*resonantHalfIndex p k=resonantParticle p k-1
    omega
  have hs := hp.comp_injective (resonant_half_injective hodd)
  have hs' : Summable (fun k=>‖truePoleCoefficient F η r σ j (resonantParticle p k-1)‖) := by
    change Summable (fun k=>‖truePoleCoefficient F η r σ j (2*index k)‖) at hs
    simpa only [hdim] using hs
  refine ⟨hs',hdecomp.trans (congrArg (·+_) (physical_resonant_reindex hF η r σ j)),hh.trans he,?_⟩
  intro k
  let n := resonantParticle p k
  let d := n-1
  have hn : 2*index k+1=n := resonant_half_index hodd k
  have hdn : d+1=n := by dsimp only [d];omega
  have hdo : Odd (d+1) := by rw [hdn];exact resonant_odd hodd k
  have hdv : F.denominator∣d+1 := by rw [hdn];exact dvd_mul_right _ _
  have hi := (hint (index k)).1
  rw [hdim k] at hi
  change truePoleCoefficient F η r σ j d=∑ u∈(transferLiftIndices d).filter (fun u=>windingMass d u<σ),physicalWindingPole F η r σ j d u
  rw [original_pole_windings F η hsel hπ hdo hdv j hi]
  apply (Finset.sum_subset (Finset.filter_subset _ _) ?_).symm
  intro u hu hnu
  exact winding_value_eq_zero F η r σ j u (le_of_not_gt (fun hu' => hnu (Finset.mem_filter.mpr ⟨hu,hu'⟩)))

theorem uniform_discarded_modes {s : ℕ} {F : Family s} (hF : Admissible F) {V : Set (Fin s→ℂ)}
    (hV : IsCompact V) (hsub : V⊆parameterSet F) :
    ∃ r>0,∃ K>0,∃ S>0,∀ σ∈Ioc (0:ℝ) S,∃ θ>0,θ≤1/16 ∧
      (∀ η∈V,selectedPoleOn F η r σ K ∧ originalPoleDecomposition F η r σ) ∧ ∀ᶠ j : ℕ in atTop,∀ η∈V,
        discardedModeMass F η r σ θ j+‖trueAnalyticRemainder F η r σ j‖≤Real.exp (upperLogScale j-(j:ℝ)) := by
  obtain ⟨S₀,hS₀,r,hr,K,hK,hdec⟩ := uniform_resonant_winding_formula hF hV hsub
  obtain ⟨S₁,hS₁,hraw⟩ := uniform_all_index_bound hF hV hsub hK
  refine ⟨r,hr,K,hK,min S₀ S₁,lt_min hS₀ hS₁,?_⟩
  intro σ hσ
  obtain ⟨D,hD,hind⟩ := hdec σ ⟨hσ.1,hσ.2.trans (min_le_left _ _)⟩
  obtain ⟨C,hC,hraw⟩ := hraw σ ⟨hσ.1,hσ.2.trans (min_le_right _ _)⟩
  let p := F.denominator
  let n := resonantParticle p
  have hp : 0<p := by have hh := hF.1;change 0<F.denominator;omega
  obtain ⟨θ,hθ,hθ₁,hw⟩ := discarded_sum_bound hC hp
  refine ⟨θ,hθ,hθ₁,?_,?_⟩
  · intro η hη
    obtain ⟨hsel,hrep⟩ := hind η hη
    exact ⟨hsel,fun j=>⟨(hrep j).1,(hrep j).2.1,(hrep j).2.2.2⟩⟩
  filter_upwards [hw,analytic_remainder_discard hD,discard_prefactor_absorbed] with j hw hRD hKj η hη
  obtain ⟨hsel,hdec⟩ := hind η hη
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
    have hs := hraw η hη r hsel d ho hd j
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
