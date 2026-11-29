import IsingCommon.UISDCLocalDiscardMass
import IsingCommon.UISDCLocalHigherWindings

/-! All windings in the actual pole contribution are now retained.
The complex error bound is uniform over the full middle range for the
same physical angular cutoff, Manuscript 2549–2566 and 2614–2617. -/
namespace LinIsing.UISDC.Negative
noncomputable section
open BoundaryJets.Tails
open Set Filter
open scoped Topology BigOperators Classical

theorem first_windings_eventually_present {σ : ℝ} (hσ : 0<σ) :
    ∀ᶠ d : ℕ in atTop,let V := (transferLiftIndices d).filter (fun u=>windingMass d u<σ)
      (0:ℤ)∈V ∧ (-1:ℤ)∈V := by
  have hlim : Tendsto (fun n : ℕ=>Real.pi^2/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hd := (hlim.comp (tendsto_add_atTop_nat 1)).eventually_lt_const hσ
  filter_upwards [hd] with d h
  change Real.pi^2/((d+1:ℕ):ℝ)<σ at h
  constructor
  · apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,?_⟩
    simpa only [windingMass,oddLift,mul_zero,zero_add,Int.cast_one,one_pow,mul_one] using h
  · apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,?_⟩
    norm_num [windingMass,oddLift] at h ⊢
    exact h

theorem split_unit_windings (d : ℕ) (σ : ℝ) (a : ℤ→ℂ)
    (h₀ : (0:ℤ)∈(transferLiftIndices d).filter (fun u=>windingMass d u<σ))
    (h₁ : (-1:ℤ)∈(transferLiftIndices d).filter (fun u=>windingMass d u<σ)) :
    (∑ k∈(transferLiftIndices d).filter (fun u=>windingMass d u<σ),a k)=
      (a 0+a (-1))+(∑ k∈(transferLiftIndices d).filter (fun u=>windingMass d u<σ ∧ u≠0 ∧ u≠-1),a k) := by
  let V := (transferLiftIndices d).filter (fun u=>windingMass d u<σ)
  have hneg : (-1:ℤ)∈V.erase 0 := Finset.mem_erase.mpr ⟨by norm_num,h₁⟩
  have he : (V.erase 0).erase (-1)=(transferLiftIndices d).filter (fun u=>windingMass d u<σ ∧ u≠0 ∧ u≠-1) := by
    ext k
    simp only [V,Finset.mem_erase,Finset.mem_filter]
    tauto
  have h := Finset.add_sum_erase V a h₀
  have h' := Finset.add_sum_erase (V.erase 0) a hneg
  rw [he] at h'
  change (∑ k∈V,a k)=_
  rw [←h,←h']
  abel

def completeMiddleApproximation {s : ℕ} (F : Family s) (η : Fin s→ℂ) (r σ θ : ℝ) : Prop :=
  ∀ e>0,∀ᶠ j : ℕ in atTop,∀ k : ℕ,let n := resonantParticle F.denominator k
    middle θ n j → ‖truePoleCoefficient F η r σ j (n-1)-model F η n j‖≤e*‖model F η n j‖

theorem physical_full_middle_estimate {s : ℕ} {F : Family s} (hF : Admissible F)
    {η : Fin s→ℂ} (hη : η∈parameterSet F) :
    ∃ r>0,∃ K>0,∃ σ>0,∃ θ>0,θ≤1/16 ∧ selectedPoleOn F η r σ K ∧
      originalPoleDecomposition F η r σ ∧ completeMiddleApproximation F η r σ θ ∧
      ∀ᶠ j : ℕ in atTop,discardedModeMass F η r σ θ j+‖trueAnalyticRemainder F η r σ j‖≤
        Real.exp (upperLogScale j-(j:ℝ)) := by
  obtain ⟨r,hr,K,hK,S,hS,hdiscard⟩ := physical_discarded_modes hF hη
  obtain ⟨S₂,hS₂,κ,hκ,C,hC,hs⟩ := unit_windings_of_true_coefficient hF hη hr
  obtain ⟨S₃,hS₃,hh⟩ := physical_higher_windings hF hη hK
  let σ := min S (min S₂ S₃)
  have hσ : 0<σ := lt_min hS (lt_min hS₂ hS₃)
  obtain ⟨sel,dec,θ,hθ,hθ₁,hd⟩ := hdiscard σ ⟨hσ,min_le_left _ _⟩
  have near := hs σ ⟨hσ,(min_le_right _ _).trans (min_le_left _ _)⟩ K sel
  have far := hh σ ⟨hσ,(min_le_right _ _).trans (min_le_right _ _)⟩ r sel θ hθ
  refine ⟨r,hr,K,hK,σ,hσ,θ,hθ,hθ₁,sel,dec,?_,hd⟩
  intro e he
  let a := min κ (e/(2*C))
  have ha : 0<a := lt_min hκ (div_pos he (by positivity))
  obtain ⟨D,hD⟩ := eventually_atTop.mp (near.and (first_windings_eventually_present hσ))
  have hlog : 0<Real.log 3 := Real.log_pos (by norm_num)
  have hexp := (Real.summable_exp_nat_mul_iff.mpr (neg_lt_zero.mpr hlog)).tendsto_atTop_zero.eventually_le_const (half_pos he)
  filter_upwards [far,middle_window_scales hθ (D+1),middle_winding_scales hθ ha,hexp] with j hf hsc hw hexp k
  dsimp only
  let n := resonantParticle F.denominator k
  let d := n-1
  intro hm
  have hnD := (hsc.2.2 n hm).1
  have hdD : D≤d := by dsimp only [d];omega
  have hn : d+1=n := by dsimp only [d];omega
  have hS := hD d hdD
  have hodd : Odd (d+1) := hn.symm ▸ (show Odd n from resonant_odd hF.2.1 k)
  have hdiv : F.denominator∣d+1 := hn.symm ▸ (show F.denominator∣n from dvd_mul_right _ _)
  have hmid : middle θ (d+1) j := hn.symm ▸ hm
  have hratio := (hw.2 n hm).1
  have hlogn := (hw.2 n hm).2
  have hδ : ((d+1:ℕ):ℝ)/Real.sqrt j≤κ := hn.symm ▸ hratio.trans (min_le_left _ _)
  obtain ⟨_,E,heq,_,hsmall⟩ := hS.1 hodd hdiv j hsc.1 hδ
  let f := physicalWindingPole F η r σ j d
  let M := model F η n j
  let H := (transferLiftIndices d).filter (fun u=>windingMass d u<σ ∧ u≠0 ∧ u≠-1)
  have hε₁ : ‖E‖≤e/2 := by
    rw [hn] at hsmall
    have h := (le_div_iff₀ (by positivity : 0<2*C)).mp (hratio.trans (min_le_right _ _))
    nlinarith only [hsmall hlogn,h]
  have hε₂ : ‖∑ u∈H,f u‖≤‖M‖*(e/2) := by
    have b := hf d hodd hdiv hmid
    rw [hn] at b
    have hexp' : Real.exp (-(j:ℝ)*Real.log 3)≤e/2 := by
      simpa only [mul_neg,neg_mul] using hexp
    exact (norm_sum_le _ _).trans (b.trans (mul_le_mul_of_nonneg_left hexp' (norm_nonneg _)))
  have hsplit := split_unit_windings d σ f hS.2.1 hS.2.2
  have hpart := (dec j).2.2 k
  change truePoleCoefficient F η r σ j d=∑ u∈(transferLiftIndices d).filter (fun u=>windingMass d u<σ),f u at hpart
  change f 0+f (-1)=model F η (d+1) j*(1+E) at heq
  rw [hn] at heq
  have he' : truePoleCoefficient F η r σ j d-M=M*E+∑ u∈H,f u := by
    rw [hpart,hsplit,heq]
    change M*(1+E)+(∑ u∈H,f u)-M=M*E+∑ u∈H,f u
    ring
  change ‖truePoleCoefficient F η r σ j d-M‖≤e*‖M‖
  rw [he']
  calc
    _≤‖M*E‖+‖∑ u∈H,f u‖ := norm_add_le _ _
    _≤‖M‖*(e/2)+‖M‖*(e/2) := add_le_add ((norm_mul _ _).le.trans (mul_le_mul_of_nonneg_left hε₁ (norm_nonneg _))) hε₂
    _=_ := by ring

end
end LinIsing.UISDC.Negative
