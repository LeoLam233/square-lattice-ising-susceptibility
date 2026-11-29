import IsingCommon.ISOConstrainedCenter
import IsingCommon.ISOSiteGerm

/-! Centering the full constrained graph preserves its signed angular
character. The unwanted linear slope terms in (5) cancel before the
actual transfer-root product is bounded. -/
namespace LinIsing.ISO
noncomputable section
open Set Filter Complex Metric
open scoped Topology BigOperators

def constrainedGraph {n : ℕ} (x v : ℝ) (r : Fin n → ℝ) (i : Fin n) : ℂ :=
  deformedAngle x (r i) (constrainedCenter x r) v

def constrainedRootProduct {n : ℕ} (x v : ℝ) (r : Fin n → ℝ) (E : ℂ) : ℂ :=
  ∏ i,transferAt (E,constrainedGraph x v r i)

theorem centered_profile_sum {n : ℕ} (hn : 0<n) (x : ℝ) (r : Fin n → ℝ) :
    ∑ i,(contourProfile x (r i)-constrainedCenter x r)=0 := by
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,constrainedCenter]
  have hn' : (n:ℝ)≠0 := by exact_mod_cast hn.ne'
  field_simp; ring

theorem constrained_graph_sum {n : ℕ} (hn : 0<n) (x v : ℝ) (r : Fin n → ℝ) :
    ∑ i,constrainedGraph x v r i = ((∑ i,r i : ℝ):ℂ) := by
  simp only [constrainedGraph,deformedAngle,Finset.sum_add_distrib,←Finset.sum_mul,←Complex.ofReal_sum,
    ←Finset.mul_sum,centered_profile_sum hn,mul_zero,Complex.ofReal_zero,zero_mul,add_zero]

theorem constrained_graph_imaginary_sum {n : ℕ} (hn : 0<n) (x v : ℝ) (r : Fin n → ℝ) :
    ∑ i,(constrainedGraph x v r i).im=0 := by
  simpa only [Complex.im_sum,Complex.ofReal_im] using congrArg Complex.im (constrained_graph_sum hn x v r)

theorem product_angle_character {n : ℕ} (q : Fin n → ℂ) : ∏ i,anglePoint (q i)=anglePoint (∑ i,q i) := by
  simp only [anglePoint,Finset.sum_mul,Complex.exp_sum]

theorem constrained_graph_character {n : ℕ} (hn : 0<n) {σ : Sign} {r : Fin n → ℝ} (hr : r∈signedAngleCube σ n) (x v : ℝ) :
    ∏ i,anglePoint (constrainedGraph x v r i)=signValue σ := by
  rw [product_angle_character,constrained_graph_sum hn,Complex.ofReal_sum,←product_angle_character (fun i => (r i:ℂ))]
  exact hr.2

theorem actual_constrained_damping_sum {n : ℕ} (hn : 0<n) (x v y : ℝ) (r : Fin n → ℝ) :
    (∑ i,continuedGraphDamping ((x,constrainedCenter x r,r i),(v,y))) =
      -Real.log ‖constrainedRootProduct x v r (energyHeight x y)‖ := by
  let c := constrainedCenter x r
  let u := fun i => transferAt (energyHeight x y,constrainedGraph x v r i)
  have hu (i : Fin n) : ‖u i‖≠0 := norm_ne_zero_iff.mpr (dispersion_ne_zero (sheetRoot_solves _))
  have hshift : (∑ i,(contourProfile x (r i)-c))=0 := centered_profile_sum hn x r
  have hψ (i : Fin n) : sheetDamping (graphSpectral ((x,c,r i),(v,y)))= -Real.log ‖u i‖ := sheetDamping_eq_log _
  change (∑ i,(phaseSlope x c*v*(contourProfile x (r i)-c)+sheetDamping (graphSpectral ((x,c,r i),(v,y)))))= -Real.log ‖∏ i,u i‖
  rw [Finset.sum_add_distrib,←Finset.mul_sum,hshift,mul_zero,zero_add,norm_prod,Real.log_prod (fun i _ => hu i)]
  simp only [hψ,Finset.sum_neg_distrib]

theorem physical_constrained_damping {n : ℕ} (hn : 0<n) {σ : Sign} {x : ℝ} (hx : 0<x) (h₂ : x<2)
    (hno : ∀ θ, onGrid σ n θ → x≠1+Real.cos θ) :
    ∃ s>0, ∃ a>0, ∀ r∈signedAngleCube σ n, ∀ v∈Icc 0 s, ∀ y∈Icc 0 s,
      a*((n:ℝ)*y+v*∑ i,(r i-constrainedCenter x r)^2)≤ -Real.log ‖constrainedRootProduct x v r (energyHeight x y)‖ := by
  let K := constrainedCenterFamily σ n x
  have hI (p : ℝ × ℝ) (hp : p∈K) : 0<p.1 ∧ p.1<2 ∧ |p.2|<endpointAngle p.1 := by
    obtain ⟨r,hr,rfl⟩ := hp
    exact ⟨hx,h₂,constrained_center_strict hn hx h₂ hno hr⟩
  obtain ⟨s,hs,a,ha,h⟩ := physical_phase_estimate (constrainedCenterFamily_compact hx h₂ σ n) hI
  refine ⟨s,hs,a,ha,?_⟩
  intro r hr v hv y hy
  have hmem : (x,constrainedCenter x r)∈K := ⟨r,hr,rfl⟩
  have hsum := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => h _ hmem (r i) (abs_le.mpr (mem_univ_pi.mp hr.1 i)) v hv y hy)
  rw [←actual_constrained_damping_sum hn]
  apply le_trans _ hsum
  apply le_of_eq
  simp only [←Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

theorem constrained_pole_exclusion {n : ℕ} (hn : 0<n) {σ : Sign} {x : ℝ} (hx : 0<x) (h₂ : x<2)
    (hno : ∀ θ, onGrid σ n θ → x≠1+Real.cos θ) :
    ∃ s>0, ∀ r∈signedAngleCube σ n, ∀ v∈Icc 0 s, ∀ y∈Ioc 0 s,
      1-signValue σ*constrainedRootProduct x v r (energyHeight x y)≠0 := by
  obtain ⟨s,hs,a,ha,h⟩ := physical_constrained_damping hn hx h₂ hno
  refine ⟨s,hs,?_⟩
  intro r hr v hv y hy hzero
  have hprod := sub_eq_zero.mp hzero
  have hnorm : ‖constrainedRootProduct x v r (energyHeight x y)‖=1 := by
    have he := congrArg norm hprod
    cases σ <;> simpa [signValue] using he.symm
  have hd := h r hr v hv y ⟨hy.1.le,hy.2⟩
  have hn' : 0<(n:ℝ) := by exact_mod_cast hn
  have hsum : 0≤∑ i,(r i-constrainedCenter x r)^2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hpos := mul_pos ha (add_pos_of_pos_of_nonneg (mul_pos hn' hy.1) (mul_nonneg hv.1 hsum))
  rw [hnorm,Real.log_one,neg_zero] at hd
  exact hpos.not_ge hd

end
end LinIsing.ISO
