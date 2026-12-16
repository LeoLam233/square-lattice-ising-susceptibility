import IsingCommon.StateFreeLaw

/-! Heat-bath comparison with free outside spins, viewed as zero exterior fields. -/

namespace LinIsing.UISDC.RealSpin.Equality
noncomputable section
open RealPlane BoundaryJets.Physical Graph Two Gibbs Filter External MeasureTheory Edges
open scoped BigOperators Topology
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

variable {x y : ℝ}
def bottom : Exterior := some (fun _=>false)

theorem strand_middle (D : Finset Λ) (d : Λ) (a : D→Bool) :
    2*strand D none d a = strand D bottom d a+strand D top d a := by
  rw [strand,strand,strand,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  have hr:=mem_anchors.mp hi
  by_cases h : i∈D
  · by_cases hj : i+d∈D
    · simp only [link,site_inside h,site_inside hj];ring
    simp [link,site,h,hj,bottom,top,field,spin]
  · have hj:=hr.resolve_left h
    simp [link,site,h,hj,bottom,top,field,spin]

theorem energy_middle (D : Finset Λ) (x y : ℝ) (a : D→Bool) :
    free D x y a=(physicalLogWeight x y D (fun _=>false) a+
      physicalLogWeight x y D (fun _=>true) a)/2 := by
  rw [←energy_none,←energy_some,←energy_some]
  change energy D none x y a=(energy D bottom x y a+energy D top x y a)/2
  simp only [energy]
  linear_combination (x/2)*strand_middle D east a+(y/2)*strand_middle D north a

theorem low_heat (D : Finset Λ) (hx : 0≤x) (hy : 0≤y)
    (a b : D→Bool) (h : a≤b) (j : D) (ha : a j=false) (hb : b j=false) :
    singleUpdate (physicalLogWeight x y D (fun _=>false)) a j ≤ singleUpdate (free D x y) b j := by
  have h₁ := physical_single_update hx hy (show (fun _:Λ=>false)≤(fun _=>false) from le_rfl)
    h j ha hb
  have h₂ := physical_single_update hx hy (show (fun _:Λ=>false)≤(fun _=>true)
    from fun _=>Bool.false_le _) h j ha hb
  rw [single_update_eq,single_update_eq,heatProbability_le] at h₁ h₂ ⊢
  rw [energy_middle,energy_middle]
  linarith only [h₁,h₂]

theorem high_heat (D : Finset Λ) (hx : 0≤x) (hy : 0≤y)
    (a b : D→Bool) (h : a≤b) (j : D) (ha : a j=false) (hb : b j=false) :
    singleUpdate (free D x y) a j ≤ singleUpdate (physicalLogWeight x y D (fun _=>true)) b j := by
  have h₁ := physical_single_update hx hy (show (fun _:Λ=>true)≤(fun _=>true) from le_rfl)
    h j ha hb
  have h₂ := physical_single_update hx hy (show (fun _:Λ=>false)≤(fun _=>true)
    from fun _=>Bool.false_le _) h j ha hb
  rw [single_update_eq,single_update_eq,heatProbability_le] at h₁ h₂ ⊢
  rw [energy_middle,energy_middle]
  linarith only [h₁,h₂]

theorem ordered_free (D : Finset Λ) (hx : 0≤x) (hy : 0≤y) (f : Obs D) (hf : Monotone f) :
    boundaryMean x y D (fun _=>false) f≤avg (free D x y) f ∧
      avg (free D x y) f≤boundaryMean x y D (fun _=>true) f := by
  rw [show avg (free D x y) f=∑ a,f a*boltzmann (free D x y) a by
      apply Finset.sum_congr rfl;intro a _;exact mul_comm _ _]
  exact ⟨monotone_expectation_of_updates _ _ (low_heat D hx hy) f hf,
    monotone_expectation_of_updates _ _ (high_heat D hx hy) f hf⟩

theorem law_sandwich (hx : 0≤x) (hy : 0≤y) (V : Finset Λ) (f : Obs V) (hf : Monotone f) :
    ∀ᶠ n in atTop,finiteLaw x y V false n f ≤ freeLaw x y V n f ∧
      freeLaw x y V n f ≤ finiteLaw x y V true n f := by
  filter_upwards [finite_in_box V] with n hn
  let g:=fun a:squareBox n→Bool=>f (innerSpins hn a)
  have h : Monotone g := fun _ _ hab=>hf (fun i=>hab ⟨i,hn i.property⟩)
  have e (s : Bool) : (fun a:squareBox n→Bool=>f (localSpins V (fillBox s n a)))=g := by
    funext a
    apply congrArg f
    funext i
    simp [localSpins,fillBox,splice,innerSpins,hn i.property]
  change boundaryMean _ _ _ _ _ ≤ freeLaw _ _ _ _ _ ∧
    freeLaw _ _ _ _ _ ≤ boundaryMean _ _ _ _ _
  rw [freeLaw,e false,e true]
  exact ordered_free _ hx hy g h

end
end LinIsing.UISDC.RealSpin.Equality

