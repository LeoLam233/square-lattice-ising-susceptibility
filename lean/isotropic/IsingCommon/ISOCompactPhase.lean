import IsingCommon.ISOGraphLift

/-! Compact extraction over all energies, slope centers and angular
positions. The two parameter bounds and the positive damping
coefficient are fixed before introducing the particle number. -/
namespace LinIsing.ISO
noncomputable section
open Set Filter Complex Metric
open scoped Topology

theorem compact_two_parameter_estimate {X : Type*} [PseudoMetricSpace X] {K : Set X}
    (P : X → ℝ → ℝ → ℝ → Prop) (hK : IsCompact K)
    (hmono : ∀ x v y a b, 0≤v → 0≤y → b≤a → P x v y a → P x v y b)
    (hloc : ∀ x∈K, ∃ a>0, ∀ᶠ t : X × (ℝ × ℝ) in 𝓝 (x,(0,0)),
      0≤t.2.1 → 0≤t.2.2 → P t.1 t.2.1 t.2.2 a) :
    ∃ ε>0, ∃ a>0, ∀ x∈K, ∀ v∈Icc 0 ε, ∀ y∈Icc 0 ε, P x v y a := by
  classical
  have hb (x : K) : ∃ a>0, ∃ δ>0, ∀ t∈ball ((x:X),((0,0):ℝ × ℝ)) δ,
      0≤t.2.1 → 0≤t.2.2 → P t.1 t.2.1 t.2.2 a := by
    obtain ⟨a,ha,hE⟩ := hloc x x.2
    obtain ⟨δ,hδ,hU⟩ := Metric.mem_nhds_iff.mp hE
    exact ⟨a,ha,δ,hδ,fun _ ht => hU ht⟩
  choose a ha δ hδ hU using hb
  obtain ⟨s,hcover⟩ := hK.elim_finite_subcover (fun x : K => ball (x:X) (δ x)) (fun _ => isOpen_ball)
    (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,mem_ball_self (hδ ⟨x,hx⟩)⟩)
  have hmin (t : Finset K) : ∃ d>0, ∀ x∈t, d≤δ x ∧ d≤a x := by
    induction t using Finset.induction_on with
    | empty => exact ⟨1,zero_lt_one,by simp⟩
    | @insert x t _ ih =>
      obtain ⟨m,hm,hmt⟩ := ih
      refine ⟨min m (min (δ x) (a x)),lt_min hm (lt_min (hδ x) (ha x)),?_⟩
      intro z hz
      rcases Finset.mem_insert.mp hz with hz|hz
      · subst z; exact ⟨(min_le_right _ _).trans (min_le_left _ _),(min_le_right _ _).trans (min_le_right _ _)⟩
      · exact ⟨(min_le_left _ _).trans (hmt z hz).1,(min_le_left _ _).trans (hmt z hz).2⟩
  obtain ⟨m,hm,hms⟩ := hmin s
  refine ⟨m/2,half_pos hm,m,hm,?_⟩
  intro x hx v hv y hy
  obtain ⟨p,hp,hxp⟩ := mem_iUnion₂.mp (hcover hx)
  have he := hms p hp
  have hvd : |v|<δ p := by rw [abs_of_nonneg hv.1]; linarith [he.1,hv.2]
  have hyd : |y|<δ p := by rw [abs_of_nonneg hy.1]; linarith [he.1,hy.2]
  have ht : (x,(v,y))∈ball ((p:X),((0,0):ℝ × ℝ)) (δ p) := by
    change dist (x,(v,y)) ((p:X),((0,0):ℝ × ℝ))<δ p
    simpa [Prod.dist_eq,Real.dist_eq,max_lt_iff] using And.intro hxp ⟨hvd,hyd⟩
  exact hmono x v y (a p) m hv.1 hy.1 he.2 (hU p _ ht hv.1 hy.1)

theorem compact_graph_phase {K : Set (ℝ × ℝ × ℝ)} (hK : IsCompact K)
    (h : ∀ p∈K, 0<p.1 ∧ p.1<2 ∧ |p.2.1|<endpointAngle p.1 ∧ |p.2.2|≤Real.pi) :
    ∃ ε>0, ∃ a>0, ∀ p∈K, ∀ v∈Icc 0 ε, ∀ y∈Icc 0 ε,
      a*(y+v*(p.2.2-p.2.1)^2)≤continuedGraphDamping (p,(v,y)) := by
  apply compact_two_parameter_estimate (P:=fun p v y a => a*(y+v*(p.2.2-p.2.1)^2)≤continuedGraphDamping (p,(v,y))) hK
  · intro p v y a b hv hy hba he
    exact (mul_le_mul_of_nonneg_right hba (add_nonneg hy (mul_nonneg hv (sq_nonneg _)))).trans he
  · intro p hp
    obtain ⟨h₀,h₂,hc,hr⟩ := h p hp
    exact phase_graph_pointwise h₀ h₂ hc hr

theorem physical_phase_estimate {K : Set (ℝ × ℝ)} (hK : IsCompact K)
    (h : ∀ p∈K, 0<p.1 ∧ p.1<2 ∧ |p.2|<endpointAngle p.1) :
    ∃ ε>0, ∃ a>0, ∀ p∈K, ∀ r : ℝ, |r|≤Real.pi → ∀ v∈Icc 0 ε, ∀ y∈Icc 0 ε,
      a*(y+v*(r-p.2)^2)≤continuedGraphDamping ((p.1,p.2,r),(v,y)) := by
  let f := fun t : (ℝ × ℝ) × ℝ => (t.1.1,t.1.2,t.2)
  let S := K ×ˢ Icc (-Real.pi) Real.pi
  have hS : IsCompact (f '' S) := (hK.prod isCompact_Icc).image (by dsimp [f]; fun_prop)
  have he (z : ℝ × ℝ × ℝ) (hz : z∈f '' S) :
      0<z.1 ∧ z.1<2 ∧ |z.2.1|<endpointAngle z.1 ∧ |z.2.2|≤Real.pi := by
    obtain ⟨⟨p,r⟩,⟨hp,hr⟩,rfl⟩ := hz
    exact ⟨(h p hp).1,(h p hp).2.1,(h p hp).2.2,abs_le.mpr hr⟩
  obtain ⟨ε,hε,a,ha,hU⟩ := compact_graph_phase hS he
  exact ⟨ε,hε,a,ha,fun p hp r hr => hU _ ⟨(p,r),⟨hp,abs_le.mp hr⟩,rfl⟩⟩

end
end LinIsing.ISO
