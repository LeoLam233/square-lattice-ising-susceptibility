import IsingCommon.StateLaw

/-! Free boxes: GKS monotonicity under any translated inclusion of volumes. -/

namespace LinIsing.UISDC.RealSpin.Equality
noncomputable section
open RealPlane BoundaryJets.Physical Graph Two Gibbs Filter External MeasureTheory Edges
open scoped BigOperators Topology
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

variable {D U : Finset Λ} {x y : ℝ} {t : Λ}

def fit (D U : Finset Λ) (t : Λ) := ∀ i∈D,i+t∈U

def into (h : fit D U t) : D ↪ U where
  toFun i:=⟨i.val+t,h _ i.property⟩
  inj' := by
    intro i j he
    apply Subtype.ext
    exact add_right_cancel (congrArg Subtype.val he : i.val+t=j.val+t)

def shifted (D : Finset Λ) (t d : Λ) :=
  (Edges.inner D d).image (fun i=>i+t)

theorem shift_subset (h : fit D U t) (d : Λ) : shifted D t d ⊆ Edges.inner U d := by
  intro j hj
  obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hj
  obtain ⟨ha,hb⟩:=Finset.mem_filter.mp hi
  exact Finset.mem_filter.mpr ⟨h _ ha,by rw [add_right_comm];exact h _ hb⟩

theorem shift_site (h : fit D U t) {i : Λ} (hi : i∈D) (σ : U→Bool) :
    plusSpin (σ ∘ into h) i=plusSpin σ (i+t) := by
  simp only [plusSpin,dite_eq_left hi,dite_eq_left (h i hi),Function.comp_apply,into,
    Function.Embedding.coeFn_mk]

theorem shift_free (h : fit D U t) (d : Λ) (σ : U→Bool) :
    freePart D d (σ ∘ into h)=∑ i∈shifted D t d,bondAt U i d σ := by
  rw [freePart,shifted,Finset.sum_image (fun _ _ _ _ e=>add_right_cancel e)]
  apply Finset.sum_congr rfl
  intro i hi
  obtain ⟨ha,hb⟩:=Finset.mem_filter.mp hi
  rw [shift_site h ha,shift_site h hb,bondAt,link,site_top,site_top,add_right_comm i d t]

theorem free_sum (U : Finset Λ) (d : Λ) (σ : U→Bool) :
    freePart U d σ=∑ i∈Edges.inner U d,bondAt U i d σ := by
  simp only [freePart,bondAt,link,site_top]

theorem extra_free (h : fit D U t) (d : Λ) :
    Positive (fun σ=>freePart U d σ-freePart D d (σ ∘ into h)) := by
  have he (σ : U→Bool) :
      freePart U d σ-freePart D d (σ ∘ into h)=
        ∑ i∈Edges.inner U d \ shifted D t d,bondAt U i d σ := by
    rw [free_sum,shift_free,Finset.sum_sdiff_eq_sub (shift_subset h d)]
  simp only [he]
  exact Positive.sum _ (fun i=>bondAt U i d) (fun _ _=>bond_pos _ _ _)

theorem free_pull (h : fit D U t) (d : Λ) :
    Positive (fun σ=>freePart D d (σ ∘ into h)) := by
  simp only [shift_free h]
  exact Positive.sum _ (fun i=>bondAt U i d) (fun _ _=>bond_pos _ _ _)

theorem free_increase (hx : 0≤x) (hy : 0≤y) (h : fit D U t)
    (A : Obs D) (ha : Positive (fun σ=>A (σ ∘ into h))) :
    avg (free D x y) A ≤ avg (free U x y) (fun σ=>A (σ ∘ into h)) := by
  rw [←unpinned (into h)]
  refine avg_mono_sub (((Positive.const hx).mul (free_pull h east)).add
    ((Positive.const hy).mul (free_pull h north))) ha ?_
  convert ((Positive.const hx).mul (extra_free h east)).add
    ((Positive.const hy).mul (extra_free h north)) using 1
  funext σ
  unfold free
  ring

theorem bond_shift (h : fit D U t) {i d : Λ} (ha : i∈D) (hb : i+d∈D)
    (σ : U→Bool) :
    bondAt D i d (σ ∘ into h)=bondAt U (i+t) d σ := by
  simp only [bondAt,link,site_top,shift_site h ha,shift_site h hb,add_right_comm i d t]

theorem bond_increase (hx : 0≤x) (hy : 0≤y) (h : fit D U t)
    {i d : Λ} (ha : i∈D) (hb : i+d∈D) :
    avg (free D x y) (bondAt D i d) ≤ avg (free U x y) (bondAt U (i+t) d) := by
  have e : (fun σ=>bondAt D i d (σ ∘ into h))=bondAt U (i+t) d :=
    funext (bond_shift h ha hb)
  rw [←e]
  exact free_increase hx hy h _ (e.symm ▸ bond_pos U (i+t) d)

end
end LinIsing.UISDC.RealSpin.Equality

