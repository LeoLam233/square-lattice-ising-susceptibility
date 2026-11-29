import IsingCommon.ISOBoundaryGrowth

/-! Before taking a separant trace remove the finite exceptional energies.
All true finite-head coefficients then have ordinary analytic extensions
on one disk. The original physical infinite tail gives a continuous
upper trace for each prescribed derivative. -/
namespace LinIsing.ISO
noncomputable section
open Set Filter Complex Metric
open scoped Topology BigOperators

theorem finite_head_formula (p : Phase) (σ : Sign) (K : ℕ) (z : ℂ) :
    finiteParticleHead p σ K z=∑ l∈headIndices p K,particleCoefficient σ (particleNumber p l) z := by
  simp only [finiteParticleHead,headIndices,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro l _
  by_cases h : particleNumber p l≤K
  · simp [h,Nat.not_lt.mpr h]
  · simp [h,lt_of_not_ge h]

theorem regular_finite_head_disk (p : Phase) (K : ℕ) :
    ∃ (x : ℝ) (G : ℂ → ℂ) (R : ℝ),0<x ∧ x<2 ∧ 0<R ∧
      AnalyticOnNhd ℂ G (ball (x:ℂ) R) ∧ EqOn G (finiteParticleHead p .plus K) (ball (x:ℂ) R∩openUpper) := by
  classical
  obtain ⟨x,_,hskip,hgrid⟩ := grid_hits_avoiding_finite p .plus (Or.inr rfl) (exceptionalEnergies .plus K)
    (a:=1/2) (b:=3/2) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨hx,h₂⟩ := admitted_energy_interval hgrid
  let S := headIndices p K
  have hloc (l : ℕ) : ∃ g : ℂ → ℂ,l∈S → AnalyticAt ℂ g (x:ℂ) ∧ g=ᶠ[𝓝[openUpper] (x:ℂ)] particleCoefficient .plus (particleNumber p l) := by
    by_cases hl : l∈S
    · let n := particleNumber p l
      have hn := physical_phase_order_positive p l
      have hnK : n≤K := (Finset.mem_filter.mp hl).2
      have hnc (q : ℝ) (hc : isCollision .plus x n q) : False := hskip (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
        ⟨n,Finset.mem_range.mpr (by omega),collision_mem_finite_energies hn hx h₂ hc⟩))
      obtain ⟨g,R,hR,ha,hg⟩ := order_without_collision_extension hn .plus hx h₂ (no_grid_endpoint_any_order hgrid .plus n hn) hnc
      refine ⟨g,fun _ => ⟨ha,?_⟩⟩
      exact Filter.eventually_of_mem (inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hR)) self_mem_nhdsWithin) (fun _ hz => hg hz)
    · exact ⟨0,fun hh => (hl hh).elim⟩
  choose g hg using hloc
  let G := fun E : ℂ => ∑ i∈S,g i E
  have hA : AnalyticAt ℂ G (x:ℂ) := Finset.analyticAt_fun_sum _ (fun i hi => (hg i hi).1)
  have he : G=ᶠ[𝓝[openUpper] (x:ℂ)] finiteParticleHead p .plus K := by
    filter_upwards [(Filter.eventually_all_finset S).mpr (fun i hi => (hg i hi).2)] with E hE
    rw [finite_head_formula]
    exact Finset.sum_congr rfl hE
  obtain ⟨r,hr,hR⟩ := Metric.mem_nhdsWithin_iff.mp he
  obtain ⟨s,hs,hS⟩ := Metric.mem_nhds_iff.mp hA.eventually_analyticAt
  refine ⟨x,G,min r s,hx,h₂,lt_min hr hs,fun E hE => hS (ball_subset_ball (min_le_right _ _) hE),?_⟩
  exact fun _ hz => hR ⟨ball_subset_ball (min_le_left _ _) hz.1,hz.2⟩

def realJetTrace (f : ℂ → ℂ) (j : ℕ) (a b : ℝ) (T : ℝ → ℂ) : Prop :=
  ContinuousOn T (Ioo a b) ∧ ∀ x∈Ioo a b,Tendsto (iteratedDeriv j f) (𝓝[openUpper] (x:ℂ)) (𝓝 (T x))

theorem physical_regular_energy_traces (p : Phase) (r : ℕ) :
    ∃ a b : ℝ,0<a ∧ a<b ∧ b<2 ∧ ∀ j≤r,∃ T : ℝ → ℂ,realJetTrace (fullEnergy p .plus) j a b T := by
  obtain ⟨x,G,R,hx,h₂,hR,hG,hEq⟩ := regular_finite_head_disk p (2*r+4)
  let δ := min R (min x (2-x))/2
  have hd : 0<δ := half_pos (lt_min hR (lt_min hx (sub_pos.mpr h₂)))
  have hdR : δ<R := (half_lt_self (lt_min hR (lt_min hx (sub_pos.mpr h₂)))).trans_le (min_le_left _ _)
  have hd₀ : δ<x := (half_lt_self (lt_min hR (lt_min hx (sub_pos.mpr h₂)))).trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hd₂ : δ<2-x := (half_lt_self (lt_min hR (lt_min hx (sub_pos.mpr h₂)))).trans_le ((min_le_right _ _).trans (min_le_right _ _))
  let a := x-δ
  let b := x+δ
  have ha : 0<a := sub_pos.mpr hd₀
  have hab : a<b := by dsimp [a,b]; linarith
  have hb : b<2 := by dsimp [b]; linarith
  obtain ⟨H,_,hH,_,_,hTrace⟩ := physical_site_tail a b ha hab.le hb r
  have hdisk {y : ℝ} (hy : y∈Ioo a b) : (y:ℂ)∈ball (x:ℂ) R := by
    rw [mem_ball,dist_eq_norm,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_lt]
    constructor <;> dsimp [a,b] at hy <;> linarith [hy.1,hy.2]
  refine ⟨a,b,ha,hab,hb,?_⟩
  intro j hj
  obtain ⟨g,hC,_,hT⟩ := hTrace p .plus j hj
  let T := fun y : ℝ => iteratedDeriv j G (y:ℂ)+g (y:ℂ)
  refine ⟨T,?_,?_⟩
  · have hhead : ContinuousOn (fun y : ℝ => iteratedDeriv j G (y:ℂ)) (Ioo a b) := fun y hy =>
      ((analytic_energy_derivative (hG _ (hdisk hy)) j).continuousAt.comp continuous_ofReal.continuousAt).continuousWithinAt
    exact hhead.add (hC.comp continuous_ofReal.continuousOn (fun y hy => ⟨⟨hy.1.le,hy.2.le⟩,⟨le_rfl,hH.le⟩⟩))
  · intro y hy
    have hha := (analytic_energy_derivative (hG _ (hdisk hy)) j).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s:=openUpper))
    have hta := hT y ⟨hy.1.le,hy.2.le⟩
    apply (hha.add hta).congr'
    let U := ball (x:ℂ) R∩openUpper
    have hU : IsOpen U := isOpen_ball.inter (isOpen_lt continuous_const continuous_im)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds (hdisk hy)),self_mem_nhdsWithin (s:=openUpper)] with E hball hu
    have hgf : G=ᶠ[𝓝 E] finiteParticleHead p .plus (2*r+4) := Filter.eventually_of_mem (hU.mem_nhds (show E∈U from ⟨hball,hu⟩)) (fun _ hh => hEq hh)
    rw [hgf.iteratedDeriv_eq j,physical_jet_head_tail_split p .plus (2*r+4) j (Or.inl (show 0<E.im from hu).ne')]

end
end LinIsing.ISO
