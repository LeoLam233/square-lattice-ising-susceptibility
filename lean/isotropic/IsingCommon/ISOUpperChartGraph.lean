import IsingCommon.ISOPositiveChart
import IsingCommon.ISORegularPartition
import IsingCommon.ISOEnergyAnalytic

/-! The original denominator gap off the charts and the sectorial
coercive bound inside every true collision cover one upper half-disk.
The unchanged fixed-graph integral is the physical particle germ there,
by continuation from its positive imaginary axis. -/
namespace LinIsing.ISO
noncomputable section
open Set Filter Complex Metric MeasureTheory
open scoped Topology BigOperators

theorem physical_fixed_graph_upper_tube {m : ℕ} (σ : Sign) {x : ℝ} (hx : 0<x) (h₂ : x<2)
    (hno : ∀ θ,onGrid σ (m+1) θ → x≠1+Real.cos θ) :
    ∃ s>0,∀ v∈Ioc 0 s,∃ ρ>0,∀ a∈angularCube m,∀ E∈ball (x:ℂ) ρ ∩ openUpper,
      AnalyticAt ℂ (sectionJoint σ) (E,independentGraph σ x v a) := by
  obtain ⟨s,hs,hreg⟩ := physical_regular_section_tube (m:=m) σ hx h₂ hno
  refine ⟨s,hs,?_⟩
  intro v hv
  let J := fun a : Fin m → ℝ => independentGraph σ x v a
  let T : Set (ℂ × (Fin m → ℝ)) := {w | 0<w.1.im → AnalyticAt ℂ (sectionJoint σ) ((x:ℂ)+w.1,J w.2)}
  let K : Set (ℂ × (Fin m → ℝ)) := {0} ×ˢ angularCube m
  have hJ : Continuous J := (independent_graph_continuous σ hx h₂).comp (continuous_const.prodMk continuous_id)
  have hK : IsCompact K := isCompact_singleton.prod (cube_compact m)
  have hKT : K⊆interior T := by
    rintro ⟨η,a⟩ ⟨hη,ha⟩
    have hzero : η=0 := mem_singleton_iff.mp hη
    subst η
    apply mem_interior_iff_mem_nhds.mpr
    by_cases hc : ∃ q,isCollision σ x (m+1) q ∧ a=centerVector m q
    · obtain ⟨q,hq,rfl⟩ := hc
      let P := fun w : ℂ × (Fin m → ℝ) => (w.1,w.2-centerVector m q)
      have hP : Continuous P := continuous_fst.prodMk (continuous_snd.sub continuous_const)
      have he : P (0,centerVector m q)=0 := by simp [P]
      have h := (he ▸ hP.continuousAt : Tendsto P (𝓝 (0,centerVector m q)) (𝓝 0)).eventually (positive_collision_section_germ hx h₂ hq hv.1)
      filter_upwards [h] with w hw
      change 0<w.1.im → AnalyticAt ℂ _ (_,J w.2)
      intro him
      have hh : centerVector m q+(w.2-centerVector m q)=w.2 := by abel
      simpa only [P,hh,J] using hw him
    · have he : ∀ b∈({a}:Set (Fin m → ℝ)),∀ q,isCollision σ x (m+1) q → b≠fun _ => q := by
        intro b hb q hq hh
        rw [mem_singleton_iff.mp hb] at hh; exact hc ⟨q,hq,hh⟩
      obtain ⟨ρ,hρ,hR⟩ := hreg v hv {a} isCompact_singleton (singleton_subset_iff.mpr ha) he
      have hf := hR a (mem_singleton _) (x:ℂ) (mem_ball_self hρ)
      have hm : Continuous (fun w : ℂ × (Fin m → ℝ) => ((x:ℂ)+w.1,J w.2)) := (continuous_const.add continuous_fst).prodMk (hJ.comp continuous_snd)
      have hopen := (isOpen_analyticAt ℂ (sectionJoint σ)).mem_nhds hf
      have hm₀ := hm.continuousAt (x:=((0:ℂ),a))
      change Tendsto (fun w : ℂ × (Fin m → ℝ) => ((x:ℂ)+w.1,J w.2)) (𝓝 ((0:ℂ),a)) (𝓝 ((x:ℂ)+0,J a)) at hm₀
      rw [add_zero] at hm₀
      have hj := hm₀.eventually hopen
      filter_upwards [hj] with w hw using fun _ => hw
  obtain ⟨ρ,hρ,hR⟩ := hK.exists_cthickening_subset_open isOpen_interior hKT
  refine ⟨ρ,hρ,?_⟩
  intro a ha E hE
  have hd : dist (E-(x:ℂ),a) ((0:ℂ),a)≤ρ := by
    rw [Prod.dist_eq,dist_self,max_eq_left (dist_nonneg (x:=E-(x:ℂ)) (y:=0)),dist_zero_right,←dist_eq_norm]; exact hE.1.le
  have hmem := interior_subset (hR (mem_cthickening_of_dist_le (E-(x:ℂ),a) ((0:ℂ),a) ρ K ⟨mem_singleton _,ha⟩ hd))
  have him : 0<(E-(x:ℂ)).im := by simpa using (show 0<E.im from hE.2)
  have hh : (x:ℂ)+(E-(x:ℂ))=E := by abel
  simpa only [hh,J] using hmem him

theorem physical_upper_graph_analytic {m : ℕ} (hm : 0<m) (σ : Sign) {x : ℝ} (hx : 0<x) (h₂ : x<2)
    (hno : ∀ θ,onGrid σ (m+1) θ → x≠1+Real.cos θ) :
    ∃ s>0,∀ v∈Ioc 0 s,∃ ρ>0,AnalyticOnNhd ℂ (constrainedGraphCoefficient (m:=m) σ x v) (ball (x:ℂ) ρ ∩ openUpper) := by
  obtain ⟨s,hs,h⟩ := physical_fixed_graph_upper_tube σ hx h₂ hno
  refine ⟨s,hs,?_⟩
  intro v hv
  obtain ⟨ρ,hρ,ht⟩ := h v hv
  let J := fun a : Fin m → ℝ => independentGraph σ x v a
  have hJ : Continuous J := (independent_graph_continuous σ hx h₂).comp (continuous_const.prodMk continuous_id)
  obtain ⟨L,hL,hB⟩ := originalGraphJacobian_ae_bound hm σ hx h₂ v
  have ha := analytic_weighted_compact_graph (cube_compact m) hJ (originalGraphJacobian_measurable σ x v).aestronglyMeasurable hL.le
    (ae_restrict_of_ae hB) (isOpen_ball.inter (isOpen_lt continuous_const continuous_im)) (sectionJoint σ) (fun E hE a h₁ => ht a h₁ E hE)
  have he : constrainedGraphCoefficient (m:=m) σ x v=(fun E => haarFactor (m+1)*∫ a in angularCube m,originalGraphJacobian σ x v a*sectionJoint σ (E,J a)) := by
    funext E; unfold constrainedGraphCoefficient; congr 1
    apply setIntegral_congr_fun (cube_compact m).measurableSet
    intro a _
    rw [spatialVolume_eq_product,profileHomotopy_physical,mul_comm]; rfl
  refine ⟨ρ,hρ,?_⟩
  rw [he]
  exact fun E hE => analyticAt_const.mul (ha E hE)

theorem physical_particle_slit_analytic {n : ℕ} (hn : 0<n) (σ : Sign) :
    AnalyticOnNhd ℂ (particleCoefficient σ n) slitEnergySet := by
  have h (p : Phase) (k : ℕ) : AnalyticOnNhd ℂ (particleCoefficient σ (particleNumber p k)) slitEnergySet := by
    have ha := selected_energy_analytic p σ (fun j => j=k)
    simpa only [tsum_ite_eq] using ha
  by_cases he : n%2=0
  · have hn' : n=particleNumber .low (n/2-1) := by simp [particleNumber]; omega
    rw [hn']; exact h _ _
  · have hn' : n=particleNumber .high (n/2) := by simp [particleNumber]; omega
    rw [hn']; exact h _ _

theorem upper_axis_identity {f g : ℂ → ℂ} {x R : ℝ} (hR : 0<R)
    (hf : AnalyticOnNhd ℂ f slitEnergySet) (hg : AnalyticOnNhd ℂ g (ball (x:ℂ) R ∩ openUpper))
    (hline : ∀ t∈Ioo 0 R,g (energyHeight x t)=f (energyHeight x t)) :
    EqOn g f (ball (x:ℂ) R ∩ openUpper) := by
  let U := ball (x:ℂ) R ∩ openUpper
  let m := R/2
  let z := energyHeight x m
  have hm : 0<m := half_pos hR
  have hmR : m<R := half_lt_self hR
  have hu : U⊆slitEnergySet := fun E hE => Or.inl (show 0<E.im from hE.2).ne'
  have hU : IsPreconnected U := ((convex_ball (x:ℂ) R).inter (convex_halfSpace_im_gt 0)).isPreconnected
  have hZ : z∈U := by
    refine ⟨?_,?_⟩
    · change dist (energyHeight x m) (x:ℂ)<R
      rw [←energyHeight_zero x,dist_energyHeight,sub_zero,abs_of_pos hm]; exact hmR
    · change 0<(energyHeight x m).im; rwa [energyHeight_im]
  apply hg.eqOn_of_preconnected_of_mem_closure (hf.mono hu) hU hZ
  rw [Metric.mem_closure_iff]
  intro δ hδ
  let s := min δ m/2
  have hs : 0<s := half_pos (lt_min hδ hm)
  have hsδ : s<δ := (half_lt_self (lt_min hδ hm)).trans_le (min_le_left _ _)
  have hsm : s<m := (half_lt_self (lt_min hδ hm)).trans_le (min_le_right _ _)
  refine ⟨energyHeight x (m+s),⟨hline _ ⟨by linarith,by dsimp [m] at hsm ⊢; linarith⟩,?_⟩,?_⟩
  · intro he
    have hi := congrArg Complex.im (mem_singleton_iff.mp he)
    change (energyHeight x (m+s)).im=(energyHeight x m).im at hi
    simp only [energyHeight_im] at hi; linarith
  · change dist (energyHeight x m) (energyHeight x (m+s))<δ
    rw [dist_energyHeight,show m-(m+s)= -s by ring,abs_neg,abs_of_pos hs]; exact hsδ

theorem physical_fixed_graph_germ {m : ℕ} (hm : 0<m) (σ : Sign) {x : ℝ} (hx : 0<x) (h₂ : x<2)
    (hno : ∀ θ,onGrid σ (m+1) θ → x≠1+Real.cos θ) :
    ∃ s>0,∀ v∈Ioc 0 s,∃ ρ>0,AnalyticOnNhd ℂ (constrainedGraphCoefficient (m:=m) σ x v) (ball (x:ℂ) ρ ∩ openUpper) ∧
      EqOn (constrainedGraphCoefficient (m:=m) σ x v) (particleCoefficient σ (m+1)) (ball (x:ℂ) ρ ∩ openUpper) := by
  obtain ⟨s,hs,hg⟩ := physical_constrained_graph_integral hm σ hx h₂ hno
  obtain ⟨s',hs',ha⟩ := physical_upper_graph_analytic hm σ hx h₂ hno
  refine ⟨min s s',lt_min hs hs',?_⟩
  intro v hv
  obtain ⟨ρ,hρ,hA⟩ := ha v ⟨hv.1,hv.2.trans (min_le_right _ _)⟩
  let R := min s ρ
  have hR : 0<R := lt_min hs hρ
  have hsub : ball (x:ℂ) R ∩ openUpper⊆ball (x:ℂ) ρ ∩ openUpper := inter_subset_inter_left _ (ball_subset_ball (min_le_right _ _))
  have hA' := hA.mono hsub
  refine ⟨R,hR,hA',upper_axis_identity hR (physical_particle_slit_analytic (Nat.succ_pos m) σ) hA' ?_⟩
  intro y hy
  exact hg y ⟨hy.1,hy.2.le.trans (min_le_left _ _)⟩ v ⟨hv.1.le,hv.2.trans (min_le_left _ _)⟩

end
end LinIsing.ISO
