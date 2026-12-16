import IsingCommon.StateTangent
import IsingCommon.StateFree

/-! Every homogeneous Gibbs law and the unconditioned free squares have the same bulk nearest bonds. -/

namespace LinIsing.UISDC.RealSpin.Equality
noncomputable section
open RealPlane BoundaryJets.Physical Graph Two Gibbs Filter External MeasureTheory Edges
open scoped BigOperators Topology
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

variable {D : Finset Λ} {q : Phase} {x y : ℝ} {i j d : Λ}

theorem bond_top (D : Finset Λ) (x y : ℝ) (i d : Λ) :
    avg (energy D top x y) (bondAt D i d) = atPlus x y D i (i+d) := by
  rw [energy_top,atPlus_eq]
  unfold bondAt link
  simp only [site_top]

theorem shifted_pair {μ : Measure Configuration} (h : homogeneousGibbs x y μ)
    (i d : Λ) :
    (∫ σ,spin σ i*spin σ (i+d) ∂μ) = correlation μ d := by
  let _:=h.1
  have h₁ : Integrable (fun σ=>spin σ 0*spin σ d) μ := by
    obtain ⟨V,f,e⟩:=Plus.pair_cylinder 0 d
    rw [funext e]; exact integrable_cylinder μ V f
  have g : (∫ σ,spin (latticeShift i σ) 0*spin (latticeShift i σ) d ∂μ) =
      ∫ σ,spin σ 0*spin σ d ∂μ := by
    have m : MeasurePreserving (latticeShift i) μ μ := h.2.1 i
    have ht : Integrable (fun σ=>spin σ 0*spin σ d) (μ.map (latticeShift i)) := m.map_eq.symm ▸ h₁
    rw [← integral_map m.measurable.aemeasurable ht.aestronglyMeasurable,m.map_eq]
  change _ = ∫ σ,spin σ 0*spin σ d ∂μ
  simpa only [spin,latticeShift,zero_add,add_comm d i] using g

theorem bond_cyl {μ : Measure Configuration} (h : homogeneousGibbs x y μ)
    (hi : i∈D) (hj : i+d∈D) : (Scheme.gibbs μ h).law D (bondAt D i d)=correlation μ d := by
  change (∫ σ,bondAt D i d (localSpins D σ) ∂μ)=_
  rw [←shifted_pair h i d]
  apply integral_congr_ae
  filter_upwards with σ
  simp only [bondAt,link,site_inside hi,site_inside hj,sgn,localSpins,spin]

theorem Scheme.eventually_translate (s : Scheme x y) (hx : 0≤x) (hy : 0≤y)
    (hi : i∈D) (hj : i+d∈D) (j : Λ) :
    ∀ᶠ n in atTop,s.law D (bondAt D i d)≤s.law (squareBox n) (bondAt (squareBox n) j d) := by
  cases s with
  | gibbs μ h =>
    filter_upwards [finite_in_box {j,j+d}] with n hn
    rw [bond_cyl h hi hj,bond_cyl h (hn (by simp : j∈({j,j+d}:Finset Λ))) (hn (by simp))]
  | free =>
    filter_upwards [finite_in_box (move (j-i) D)] with n hn
    have g : fit D (squareBox n) (j-i) :=
      fun z hz=>hn (Finset.mem_image.mpr ⟨z,hz,rfl⟩)
    change avg (energy D none x y) _ ≤ avg (energy (squareBox n) none x y) _
    rw [energy_none,energy_none]
    simpa only [add_sub_cancel] using bond_increase hx hy g hi hj

theorem Scheme.pressure (s : Scheme x y) (h : realPhase q x y) (hd : direction d)
    {c : ℝ} (hc : ∀ n,∀ i∈squareBox n,
      s.law (squareBox (n+1)) (bondAt (squareBox (n+1)) i d)≤c) :
    Plus.pair x y d ≤ c := by
  apply pressure_limit h hd
  intro δ hp u v he hq n
  let L:=s.law (squareBox (n+1))
  have hl : L (bulk n d) ≤ width n*c := by
    have g : bulk n d = ∑ i∈squareBox n,bondAt (squareBox (n+1)) i d := by
      funext σ; simp only [bulk,Finset.sum_apply,bondAt]
    rw [g,map_sum]
    simpa only [width,Finset.sum_const,nsmul_eq_mul] using Finset.sum_le_sum (hc n)
  have h₁ : δ*(width n*Plus.pair u v d)-gain x y u v*band n ≤ L (δ • bulk n d) := by
    apply s.le_law
    intro b
    rw [sub_le_iff_le_add]
    change _≤avg _ (fun σ=>δ*bulk n d σ)+_
    rw [avg_scale]
    exact pressure_box h.1.le h.2.1.le hq.1.le hq.2.1.le hp hd he n b
  rw [map_smul,smul_eq_mul] at h₁
  exact (sub_le_iff_le_add.mp h₁).trans
    (add_le_add (mul_le_mul_of_nonneg_left hl hp.le) le_rfl)

theorem Scheme.edge_limit (s : Scheme x y) (h : realPhase q x y)
    (j : Λ) (hd : direction d) :
    Tendsto (fun n=>s.law (squareBox n) (bondAt (squareBox n) j d)) atTop
      (𝓝 (Plus.pair x y d)) := by
  apply tendsto_order.mpr
  constructor
  · intro c hc
    by_contra! hnot
    apply hc.not_ge
    apply s.pressure h hd
    intro n i hi
    obtain ⟨k,hk,hk'⟩ := (hnot.and_eventually
      (s.eventually_translate h.1.le h.2.1.le (box_mono (Nat.le_succ n) hi) (interior hi hd) j)).exists
    exact hk'.trans hk
  intro c hc
  have ht := atPlus_tendsto h.1.le h.2.1.le j (j+d)
  rw [add_sub_cancel_left] at ht
  filter_upwards [ht.eventually (gt_mem_nhds hc)] with n hn
  simpa only [bond_top] using
    (s.le_plus h.1.le h.2.1.le (bond_pos (squareBox n) j d)).trans_lt
      (show avg (energy (squareBox n) top x y) (bondAt (squareBox n) j d)<c by
        rw [bond_top];exact hn)

end
end LinIsing.UISDC.RealSpin.Equality

