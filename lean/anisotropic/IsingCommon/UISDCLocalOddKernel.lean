import IsingCommon.UISDCLocalOddIntegrals
import IsingCommon.UISDCLocalInwardDisks
import IsingCommon.UISDCLocalGaussianEnvelope

/-! Full normalized particle density on the complex disks about the inward
ray. The estimates include the edge and the dependent last angle. -/
namespace LinIsing.UISDC.Negative
noncomputable section
open Set Complex Metric MeasureTheory BoundaryJets.Tails
open scoped Topology BigOperators

theorem coth_on_right_half {z : ℂ} (hz : 0<z.re) :
    1-exp (-z)≠0 ∧ ‖(1+exp (-z))/(1-exp (-z))‖≤1+2/z.re := by
  let v := exp z
  let x := Real.exp z.re
  have h₁ : 1<x := Real.one_lt_exp_iff.mpr hz
  have hn : ‖v‖=x := norm_exp _
  have hv : v≠0 := exp_ne_zero _
  have he : z.re≤x-1 := by dsimp only [x];linarith only [Real.add_one_le_exp z.re]
  have hlow : x-1≤‖v-1‖ := by simpa only [hn,norm_one] using norm_sub_norm_le v 1
  have hv1 : v≠1 := by intro hh;rw [hh,norm_one] at hn;exact h₁.ne hn
  have heq : exp (-z)=v⁻¹ := exp_neg _
  have hden : 1-exp (-z)≠0 := sub_ne_zero.mpr (by rw [heq];exact fun h => hv1 (by simpa using (congrArg Inv.inv h).symm))
  refine ⟨hden,?_⟩
  have hval : (1+exp (-z))/(1-exp (-z))=(v+1)/(v-1) := by
    rw [heq];field_simp [hv,sub_ne_zero.mpr hv1]
  rw [hval,norm_div]
  have hp := sub_pos.mpr h₁
  calc _≤(x+1)/(x-1) := div_le_div₀ (by positivity) (by simpa only [hn,norm_one] using norm_add_le v 1) hp hlow
       _=1+2/(x-1) := by field_simp;ring
       _≤_ := add_le_add_right (div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤2) hz he) 1

theorem odd_torus_kernel_disk {s : ℕ} {F : Family s} (hF : Admissible F)
    {K : Set (Fin s→ℂ)} (hK : IsCompact K) (hsub : K⊆parameterSet F) :
    ∃ e₀>0,∃ a>0,∃ A>0,∃ κ>0,∃ L>0,∀ η∈K,∀ d : ℕ,Odd (d+1) → ∀ x : Fin d→ℝ,
      let n : ℕ := d+1
      ∀ e∈Icc (0:ℝ) e₀,∀ z∈closedBall (-(e:ℂ)) (a*(e+1/(n:ℝ)^2)),
        AnalyticAt ℂ (fun t => oddTorusDensity F η t x) z ∧
          ‖oddTorusDensity F η z x‖≤L*(n:ℝ)*(A^n*Real.exp (-κ*(n:ℝ)^2)) := by
  obtain ⟨r,hr,A,hA,κ,hκ,hw⟩ := physical_negative_gaussian hF hK hsub
  obtain ⟨E,hE,a₀,ha₀,c,hc,hg⟩ := physical_inward_disks hF hK hsub
  let e₀ := min E (min (r/4) 1)
  let a := min a₀ (r/8)
  let L := 1+2/c
  have he₀ : 0<e₀ := lt_min hE (lt_min (by positivity) zero_lt_one)
  have ha : 0<a := lt_min ha₀ (by positivity)
  have hL : 0<L := by dsimp [L];positivity
  refine ⟨e₀,he₀,a,ha,A,hA,κ,hκ,L,hL,?_⟩
  intro η hη d ho x
  let n := d+1
  let q := physicalShortDisplacements x
  let B := fun z : ℂ => F.chart z η
  let G := fun t : ℂ => edgeGamma (phase F) B t (fun i => (q i:ℂ))
  let H := fun t : ℂ => edgeWeight (phase F) B (chosenLog F.logSheet (B t)) t (fun i => (q i:ℂ))
  have hn : (1:ℝ)≤n := by exact_mod_cast Nat.succ_pos d
  have hn' := zero_lt_one.trans_le hn
  have hq (i) : |q i|≤Real.pi := transferShortAngle_abs_le _
  obtain ⟨hH,hHb⟩ := hw η hη n q hq
  dsimp only
  intro e he z hz
  have he' : e∈Icc (0:ℝ) E := ⟨he.1,he.2.trans (min_le_left _ _)⟩
  have hscale : 0≤e+1/(n:ℝ)^2 := add_nonneg he.1 (by positivity)
  have hzo := closedBall_subset_closedBall (mul_le_mul_of_nonneg_right (min_le_left a₀ (r/8)) hscale) hz
  have ht : z∈closedBall (0:ℂ) r := (inward_disk_geometry hr hn he.1 he.2
    ((min_le_right _ _).trans (min_le_right _ _)) ((min_le_right _ _).trans (min_le_left _ _)) ha (min_le_right _ _) hz).2.1
  have hd : AnalyticAt ℂ G z ∧ c*((n:ℝ)*e+1/(n:ℝ))≤(G z).re := by
    simpa only [n,Nat.cast_add,Nat.cast_one] using hg η hη d ho x e he' z (by simpa only [n,Nat.cast_add,Nat.cast_one] using hzo)
  have hcg : c/(n:ℝ)≤(G z).re := by linarith only [hd.2,mul_nonneg hc.le (mul_nonneg hn'.le he.1),show c*(1/(n:ℝ))=c/n by ring]
  have hpos := (div_pos hc hn').trans_le hcg
  obtain ⟨hdn,hct⟩ := coth_on_right_half hpos
  have hr₀ : 2/(G z).re≤(2/c)*(n:ℝ) := by
    calc _≤2/(c/(n:ℝ)) := div_le_div_of_nonneg_left (by norm_num) (div_pos hc hn') hcg
         _=_ := by field_simp
  have hh : ‖(1+exp (-G z))/(1-exp (-G z))‖≤L*(n:ℝ) := hct.trans (by dsimp only [L];linarith only [hr₀,hn])
  have hExp : AnalyticAt ℂ (fun w => exp (-G w)) z := hd.1.neg.cexp
  refine ⟨((analyticAt_const.add hExp).div (analyticAt_const.sub hExp) hdn).mul (hH z ht),?_⟩
  change ‖((1+exp (-G z))/(1-exp (-G z)))*H z‖≤_
  rw [norm_mul]
  exact mul_le_mul hh (hHb z ht) (norm_nonneg _) (mul_nonneg hL.le hn'.le)

end
end LinIsing.UISDC.Negative
