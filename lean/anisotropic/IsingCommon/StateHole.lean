import IsingCommon.StateSystem

/-! Dominating a signed or free boundary also after deleting one designated bond. -/

namespace LinIsing.UISDC.RealSpin.Equality
noncomputable section
open RealPlane BoundaryJets.Physical Graph Two Gibbs Filter External MeasureTheory Edges
open scoped BigOperators Topology
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

variable {D : Finset Λ} {x y : ℝ} {i d : Λ}

def bondAt (D : Finset Λ) (i d : Λ) := link D top i d

theorem site_self (i : Λ) (D : Finset Λ) : Positive (site D top i) := by
  by_cases h : i∈D
  · rw [site_inside h]
    exact Positive.spin _
  unfold site
  simp only [dite_eq_right h,top,field,spin,ite_true]
  exact Positive.const zero_le_one

theorem bond_pos (D : Finset Λ) (i d : Λ) : Positive (bondAt D i d) :=
  (site_self i D).mul (site_self (i+d) D)

theorem bond_unit (D : Finset Λ) (i d : Λ) (σ : D→Bool) :
    bondAt D i d σ=1 ∨ bondAt D i d σ= -1 := by
  simp only [bondAt,link,site_top,plusSpin]
  split_ifs <;> norm_num

theorem subtract_link (b : Exterior) (hi : i∈D) (hj : i+d∈D) (σ : D→Bool) :
    strand D b d σ-bondAt D i d σ = ∑ k∈(anchors D d).erase i,link D b k d σ := by
  have h : link D b i d = bondAt D i d := by
    funext a; simp only [bondAt,link,site_inside hi,site_inside hj]
  rw [strand,←h,Finset.sum_erase_eq_sub (mem_anchors.mpr (.inl hi))]

theorem hole_strand (b : Exterior) (hi : i∈D) (hj : i+d∈D) :
    Coupled (fun σ=>strand D top d σ-bondAt D i d σ)
      (fun σ=>strand D b d σ-bondAt D i d σ) := by
  simp only [subtract_link _ hi hj]
  exact Coupled.sum _ (fun k=>link D top k d) (fun k=>link D b k d)
    (fun k _=>(site_coupled b k).mul (site_coupled b (k+d)))

theorem hole_energy (hx : 0≤x) (hy : 0≤y) (b : Exterior)
    (hd : direction d) (hi : i∈D) (hj : i+d∈D) :
    Coupled (cut (energy D top x y) (bondAt D i d) (Edges.strength x y d))
      (cut (energy D b x y) (bondAt D i d) (Edges.strength x y d)) := by
  rcases hd with rfl|rfl
  · convert ((same (Positive.const hx)).mul (hole_strand b hi hj)).add
      ((same (Positive.const hy)).mul (strand_coupled b north)) using 1 <;>
      funext σ <;> simp only [cut,energy,Edges.strength,ite_true] <;> ring
  have h : north≠east := by simp [north,east]
  convert ((same (Positive.const hx)).mul (strand_coupled b east)).add
    ((same (Positive.const hy)).mul (hole_strand b hi hj)) using 1 <;>
    funext σ <;> simp only [cut,energy,Edges.strength,ite_eq_right h] <;> ring

theorem comparison_box (hx : 0≤x) (hy : 0≤y) (b : Exterior)
    {f : Obs D} (hf : Positive f) :
    avg (energy D b x y) f ≤ avg (energy D top x y) f :=
  comparison (energy_coupled hx hy D b) hf

theorem comparison_hole (hx : 0≤x) (hy : 0≤y) (b : Exterior)
    (hd : direction d) (hi : i∈D) (hj : i+d∈D) {f : Obs D} (hf : Positive f) :
    let K:=energy D b x y
    let H:=energy D top x y
    let e:=bondAt D i d
    cutIneq (Edges.strength x y d) (avg K f) (avg K (fun σ=>f σ*e σ)) (avg K e)
      (avg H f) (avg H (fun σ=>f σ*e σ)) (avg H e) :=
  cut_comparison_signed _ (hole_energy hx hy b hd hi hj) (bond_unit D i d) hf

end
end LinIsing.UISDC.RealSpin.Equality

