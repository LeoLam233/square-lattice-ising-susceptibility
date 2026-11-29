import IsingCommon.ISOContourPairs
import Mathlib.Topology.MetricSpace.Thickening

/-! An open complex energy/angle neighborhood of each fixed graph in
(5) with a uniform positive lower bound. Both members of a pair may
even undergo independent complex perturbations within this radius. -/
namespace LinIsing.ISO
noncomputable section
open Set Filter Complex Metric
open scoped Topology

def transferDomain : Set (ℂ × ℂ) := {z | AnalyticAt ℂ sheetRoot (z.1-cos z.2)}
def transferAt (z : ℂ × ℂ) : ℂ := sheetRoot (z.1-cos z.2)

theorem transferDomain_open : IsOpen transferDomain :=
  (isOpen_analyticAt ℂ sheetRoot).preimage (f:=fun z : ℂ × ℂ => z.1-cos z.2) (by fun_prop)

theorem transferAt_analytic {z : ℂ × ℂ} (hz : z∈transferDomain) : AnalyticAt ℂ transferAt z := by
  have ha : AnalyticAt ℂ sheetRoot (z.1-cos z.2) := hz
  exact ha.comp (f:=fun p : ℂ × ℂ => p.1-cos p.2) (analyticAt_fst.sub (Complex.analyticAt_cos.comp (f:=fun p : ℂ × ℂ => p.2) analyticAt_snd))

theorem stable_transfer_gap {S : Set (ℂ × ℂ)} (hS : IsCompact S) (hSU : S⊆transferDomain)
    (hgap : ∀ p∈S, ∀ q∈S, 1-transferAt p*transferAt q≠0) :
    ∃ ρ>0, ∃ d>0, ∀ p∈S, ∀ q∈S, ∀ z w : ℂ × ℂ, dist z p≤ρ → dist w q≤ρ →
      z∈transferDomain ∧ d≤‖1-(transferAt z)^2‖ ∧ d≤‖1-transferAt z*transferAt w‖ := by
  classical
  rcases S.eq_empty_or_nonempty with h|h
  · subst S; exact ⟨1,zero_lt_one,1,zero_lt_one,by simp⟩
  let G := fun t : (ℂ × ℂ) × (ℂ × ℂ) => ‖1-transferAt t.1*transferAt t.2‖
  have hcont {t : (ℂ × ℂ) × (ℂ × ℂ)} (h1 : t.1∈transferDomain) (h2 : t.2∈transferDomain) : ContinuousAt G t :=
    (continuousAt_const.sub (((transferAt_analytic h1).continuousAt.comp (f:=Prod.fst) continuousAt_fst).mul
      ((transferAt_analytic h2).continuousAt.comp (f:=Prod.snd) continuousAt_snd))).norm
  obtain ⟨z₀,hz₀,hmin⟩ := (hS.prod hS).exists_isMinOn (h.prod h) (f:=G)
    (fun t ht => (hcont (hSU ht.1) (hSU ht.2)).continuousWithinAt)
  let d := G z₀/2
  have hd : 0<d := half_pos (norm_pos_iff.mpr (hgap _ hz₀.1 _ hz₀.2))
  let V := {t : (ℂ × ℂ) × (ℂ × ℂ) | t.1∈transferDomain ∧ t.2∈transferDomain ∧ d<G t}
  have hsub : S ×ˢ S ⊆ interior V := by
    rintro t ht
    have h1 := hSU ht.1
    have h2 := hSU ht.2
    have hh : d<G t := by have hle : G z₀≤G t := hmin ht; dsimp [d] at hd ⊢; linarith
    rw [mem_interior_iff_mem_nhds]
    filter_upwards [continuousAt_fst.tendsto.eventually (transferDomain_open.mem_nhds h1),
      continuousAt_snd.tendsto.eventually (transferDomain_open.mem_nhds h2),
      continuousAt_const.eventually_lt (hcont h1 h2) hh] with u h1 h2 h3
    exact ⟨h1,h2,h3⟩
  obtain ⟨ρ,hρ,hthick⟩ := (hS.prod hS).exists_cthickening_subset_open isOpen_interior hsub
  have hh {p q z w : ℂ × ℂ} (hp : p∈S) (hq : q∈S) (hz : dist z p≤ρ) (hw : dist w q≤ρ) :
      (z,w)∈V := interior_subset (hthick (mem_cthickening_of_dist_le (z,w) (p,q) ρ (S ×ˢ S) ⟨hp,hq⟩
        (by simpa [Prod.dist_eq] using And.intro hz hw)))
  refine ⟨ρ,hρ,d,hd,?_⟩
  intro p hp q hq z w hz hw
  have hpair := hh hp hq hz hw
  have hone := hh hp hp hz hz
  exact ⟨hpair.1,by simpa [G,pow_two] using hone.2.2.le,hpair.2.2.le⟩

def graphEnergyAngle (v : ℝ) (p : GraphBase) : ℂ × ℂ := ((p.1:ℂ),deformedAngle p.1 p.2.2 p.2.1 v)

theorem graphEnergyAngle_continuousAt (v : ℝ) {p : GraphBase} (hp : graphBaseAdmitted p) : ContinuousAt (graphEnergyAngle v) p := by
  have hF : ContinuousAt (fun t : GraphBase => contourProfile t.1 t.2.2) p :=
    (contourProfile_joint_continuousAt hp.1 hp.2.1).comp_of_eq (g:=fun u : ℝ × ℝ => contourProfile u.1 u.2)
      (f:=fun t : GraphBase => (t.1,t.2.2)) (by fun_prop) rfl
  unfold graphEnergyAngle deformedAngle; fun_prop (disch := assumption)

theorem graph_fixed_spectral (v : ℝ) (p : GraphBase) :
    graphSpectral (p,(v,0))=(graphEnergyAngle v p).1-cos (graphEnergyAngle v p).2 := by
  simp [graphSpectral,deformedSpectral,graphEnergyAngle]

theorem physical_contour_gaps {K : Set GraphBase} (hK : IsCompact K) (hA : ∀ p∈K, graphBaseAdmitted p) :
    ∃ ε>0,
      (∀ p∈K, ∀ q∈K, ∀ v∈Icc 0 ε, ∀ y∈Icc 0 ε, 0<v+y →
        AnalyticAt ℂ sheetRoot (graphSpectral (p,(v,y))) ∧ 1-(graphTransfer (p,(v,y)))^2≠0 ∧
        1-graphTransfer (p,(v,y))*graphTransfer (q,(v,y))≠0) ∧
      ∀ v : ℝ, 0<v → v≤ε → ∃ ρ>0, ∃ d>0, ∀ p∈K, ∀ q∈K, ∀ z w : ℂ × ℂ,
        dist z (graphEnergyAngle v p)≤ρ → dist w (graphEnergyAngle v q)≤ρ →
        z∈transferDomain ∧ d≤‖1-(transferAt z)^2‖ ∧ d≤‖1-transferAt z*transferAt w‖ := by
  obtain ⟨ε,hε,hU⟩ := compact_graph_nonvanishing hK hA
  refine ⟨ε,hε,hU,?_⟩
  intro v hv hvε
  let S := graphEnergyAngle v '' K
  have hS : IsCompact S := hK.image_of_continuousOn (fun p hp => (graphEnergyAngle_continuousAt v (hA p hp)).continuousWithinAt)
  have hSU : S⊆transferDomain := by
    rintro _ ⟨p,hp,rfl⟩
    have h := (hU p hp p hp v ⟨hv.le,hvε⟩ 0 ⟨le_rfl,hε.le⟩ (by simpa using hv)).1
    rwa [graph_fixed_spectral] at h
  have hG (p : ℂ × ℂ) (hp : p∈S) (q : ℂ × ℂ) (hq : q∈S) : 1-transferAt p*transferAt q≠0 := by
    obtain ⟨P,hP,rfl⟩ := hp; obtain ⟨Q,hQ,rfl⟩ := hq
    simpa only [transferAt,graphTransfer,graph_fixed_spectral] using (hU P hP Q hQ v ⟨hv.le,hvε⟩ 0 ⟨le_rfl,hε.le⟩ (by simpa using hv)).2.2
  obtain ⟨ρ,hρ,d,hd,hgap⟩ := stable_transfer_gap hS hSU hG
  exact ⟨ρ,hρ,d,hd,fun p hp q hq => hgap _ ⟨p,hp,rfl⟩ _ ⟨q,hq,rfl⟩⟩

end
end LinIsing.ISO
