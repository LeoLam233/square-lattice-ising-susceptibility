import IsingCommon.UISDCGibbsSpinFlip

/-! Every real spin cylinder is determined by stochastic domination and
the individual one-site means, using precisely L times the sum of the
spins plus or minus the given observable. -/
noncomputable section
namespace LinIsing.UISDC.Gibbs
open Set Filter MeasureTheory BoundaryJets.Physical
open scoped Topology BigOperators

def totalSpin (V : Finset LatticeSite) : (V→Bool)→ℝ := ∑ i : V,localSpin i

theorem total_gap {V : Finset LatticeSite} {a b : V→Bool} (hab : a≤b) (hne : a≠b) :
    2≤totalSpin V b-totalSpin V a := by
  classical
  obtain ⟨i,hi⟩ : ∃ i,a i≠b i := Function.ne_iff.mp hne
  have hpair := hab i
  have ha : a i=false := by
    cases h : a i <;> cases k : b i <;> simp_all
    exact ((by decide : ¬(true≤false)) hpair).elim
  have hb : b i=true := by cases h : a i <;> cases k : b i <;> simp_all
  simp only [totalSpin,Finset.sum_apply,←Finset.sum_sub_distrib]
  have hh := Finset.single_le_sum (f:=fun j : V => localSpin j b-localSpin j a)
    (fun j _ => sub_nonneg.mpr (localSpin_monotone j hab)) (Finset.mem_univ i)
  exact le_trans (by norm_num [localSpin,ha,hb]) hh

theorem cylinder_monotone_comparisons (V : Finset LatticeSite) (f : (V→Bool)→ℝ) :
    ∃ L : ℝ, 0≤L ∧ Monotone (L • totalSpin V+f) ∧ Monotone (L • totalSpin V-f) := by
  classical
  let L := ∑ a : V→Bool, |f a|
  have hL : 0≤L := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hbound (a : V→Bool) : |f a|≤L :=
    Finset.single_le_sum (fun j (_ : j∈Finset.univ) => abs_nonneg (f j)) (Finset.mem_univ a)
  have hdiff (a b : V→Bool) (hab : a≤b) (hne : a≠b) := mul_le_mul_of_nonneg_left (total_gap hab hne) hL
  refine ⟨L,hL,?_,?_⟩
  · intro a b hab
    by_cases he : a=b
    · exact he ▸ le_rfl
    · change L*totalSpin V a+f a≤L*totalSpin V b+f b
      have hh := hdiff a b hab he
      have h₁ := (abs_le.mp (hbound a)).2
      have h₂ := (abs_le.mp (hbound b)).1
      linarith
  · intro a b hab
    by_cases he : a=b
    · exact he ▸ le_rfl
    · change L*totalSpin V a-f a≤L*totalSpin V b-f b
      have hh := hdiff a b hab he
      have h₁ := (abs_le.mp (hbound b)).2
      have h₂ := (abs_le.mp (hbound a)).1
      linarith

/-- Upper and lower stochastic inequalities have the same quantitative
effect once all one-site means of the two laws approach equality. -/
theorem cylinder_limit_of_order {V : Finset LatticeSite}
    (law : ((V→Bool)→ℝ)→ₗ[ℝ]ℝ) (box : ℕ→((V→Bool)→ℝ)→ₗ[ℝ]ℝ)
    (hs : ∀ i : V,Tendsto (fun n => box n (localSpin i)) atTop (𝓝 (law (localSpin i))))
    (horder : (∀ g : (V→Bool)→ℝ,Monotone g → ∀ᶠ n : ℕ in atTop,law g≤box n g) ∨
      (∀ g : (V→Bool)→ℝ,Monotone g → ∀ᶠ n : ℕ in atTop,box n g≤law g))
    (f : (V→Bool)→ℝ) : Tendsto (fun n => box n f) atTop (𝓝 (law f)) := by
  classical
  obtain ⟨L,_,hp,hm⟩ := cylinder_monotone_comparisons V f
  have htot : Tendsto (fun n => box n (totalSpin V)) atTop (𝓝 (law (totalSpin V))) := by
    simp only [totalSpin,map_sum]
    exact tendsto_finsetSum _ (fun i _ => hs i)
  have hsmall : Tendsto (fun n => L*(box n (totalSpin V)-law (totalSpin V))) atTop (𝓝 0) := by
    simpa only [sub_self,mul_zero] using (htot.sub_const (law (totalSpin V))).const_mul L
  have lo : Tendsto (fun _ : ℕ => law f) atTop (𝓝 (law f)) := tendsto_const_nhds
  rcases horder with h|h
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (f:=fun n : ℕ => box n f)
      (g:=fun n => law f-L*(box n (totalSpin V)-law (totalSpin V)))
      (h:=fun n => law f+L*(box n (totalSpin V)-law (totalSpin V)))
    · simpa only [sub_zero] using lo.sub hsmall
    · simpa only [add_zero] using lo.add hsmall
    · filter_upwards [h _ hp] with n ha
      simp only [map_add,map_smul,smul_eq_mul] at ha
      linarith
    · filter_upwards [h _ hm] with n ha
      simp only [map_sub,map_smul,smul_eq_mul] at ha
      linarith
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (f:=fun n : ℕ => box n f)
      (g:=fun n => law f+L*(box n (totalSpin V)-law (totalSpin V)))
      (h:=fun n => law f-L*(box n (totalSpin V)-law (totalSpin V)))
    · simpa only [add_zero] using lo.add hsmall
    · simpa only [sub_zero] using lo.sub hsmall
    · filter_upwards [h _ hm] with n ha
      simp only [map_sub,map_smul,smul_eq_mul] at ha
      linarith
    · filter_upwards [h _ hp] with n ha
      simp only [map_add,map_smul,smul_eq_mul] at ha
      linarith

end LinIsing.UISDC.Gibbs
