import IsingCommon.ISOBoundaryRoots
import IsingCommon.ISOCompactPhase

/-! Real one-body and two-body denominators along the full homotopy.
Only a simultaneous approach to two printed branch endpoints needs
a limiting argument, where both actual roots have strict norm < 1. -/
namespace LinIsing.ISO
noncomputable section
open Set Filter Complex Metric
open scoped Topology

abbrev GraphBase := ℝ × ℝ × ℝ

def graphTransfer (t : PhaseParameters) : ℂ := sheetRoot (graphSpectral t)
def graphBaseAdmitted (p : GraphBase) : Prop :=
  0<p.1 ∧ p.1<2 ∧ |p.2.1|<endpointAngle p.1 ∧ |p.2.2|≤Real.pi

theorem graph_zero_spectral (p : GraphBase) : graphSpectral (p,(0,0))=((p.1-Real.cos p.2.2:ℝ):ℂ) := by
  simp [graphSpectral,deformedSpectral,deformedAngle]

theorem graph_transfer_continuous_zero (p : GraphBase) (h : graphBaseAdmitted p) :
    ContinuousAt graphTransfer (p,(0,0)) := by
  have hw : -1<p.1-Real.cos p.2.2 := by linarith [h.1,Real.cos_le_one p.2.2]
  have hs : ContinuousAt sheetRoot (graphSpectral (p,(0,0))) := graph_zero_spectral p ▸ sheetRoot_continuous_real hw
  exact hs.comp' (graphSpectral_continuousAt _ h.1 h.2.1)

theorem graph_endpoint_angle {p : GraphBase} (hp : graphBaseAdmitted p) (he : p.1-Real.cos p.2.2=1) :
    |p.2.2|=endpointAngle p.1 := by
  have hc : Real.cos |p.2.2|= p.1-1 := by rw [Real.cos_abs]; linarith
  rw [←Real.arccos_cos (abs_nonneg p.2.2) hp.2.2.2,hc]; rfl

theorem graph_endpoint_inside {p : GraphBase} (hp : graphBaseAdmitted p) (he : p.1-Real.cos p.2.2=1) :
    ∀ᶠ t : PhaseParameters in 𝓝 (p,(0,0)), 0≤t.2.1 → 0≤t.2.2 → 0<t.2.1+t.2.2 →
      AnalyticAt ℂ sheetRoot (graphSpectral t) ∧ ‖graphTransfer t‖<1 := by
  let P := fun t : PhaseParameters => Real.sin t.1.2.2*(contourProfile t.1.1 t.1.2.2-t.1.2.1)
  have ht := graph_endpoint_angle hp he
  have hP : 0<P (p,(0,0)) := by
    change 0<Real.sin p.2.2*(contourProfile p.1 p.2.2-p.2.1)
    rcases le_or_gt 0 p.2.2 with h|h
    · rw [abs_of_nonneg h] at ht; rw [ht]; exact endpoint_profile_product hp.1 hp.2.1 hp.2.2.1 .plus
    · rw [abs_of_neg h] at ht
      rw [show p.2.2= -endpointAngle p.1 by linarith]; exact endpoint_profile_product hp.1 hp.2.1 hp.2.2.1 .minus
  have hF : ContinuousAt (fun t : PhaseParameters => contourProfile t.1.1 t.1.2.2) (p,(0,0)) :=
    (contourProfile_joint_continuousAt hp.1 hp.2.1).comp_of_eq (g:=fun u : ℝ × ℝ => contourProfile u.1 u.2)
      (f:=fun t : PhaseParameters => (t.1.1,t.1.2.2)) (by fun_prop) rfl
  have hpc : ContinuousAt P (p,(0,0)) := by dsimp [P]; fun_prop (disch := assumption)
  filter_upwards [continuousAt_const.eventually_lt hpc hP] with t hpt hv hy hsum
  have hi := endpoint_im_lower (y:=t.2.2) hv hpt (le_refl (P t))
  have his : 0<(graphSpectral t).im := by
    apply lt_of_lt_of_le _ hi
    rcases eq_or_lt_of_le hv with hv0|hv'
    · rw [←hv0] at hsum ⊢; simpa using hsum
    · exact add_pos_of_nonneg_of_pos hy (mul_pos hpt hv')
  refine ⟨sheetRoot_analytic_upper his,?_⟩
  rw [graphTransfer,sheetRoot_at_upper his]; exact (diskRoot_spec (Or.inl his.ne')).2

theorem graph_root_analytic_near {p : GraphBase} (hp : graphBaseAdmitted p) :
    ∀ᶠ t : PhaseParameters in 𝓝 (p,(0,0)), 0≤t.2.1 → 0≤t.2.2 → 0<t.2.1+t.2.2 →
      AnalyticAt ℂ sheetRoot (graphSpectral t) := by
  by_cases he : p.1-Real.cos p.2.2=1
  · filter_upwards [graph_endpoint_inside hp he] with t ht hv hy hs
    exact (ht hv hy hs).1
  · have hw : -1<p.1-Real.cos p.2.2 := by linarith [hp.1,Real.cos_le_one p.2.2]
    have ha : AnalyticAt ℂ sheetRoot (graphSpectral (p,(0,0))) := graph_zero_spectral p ▸ sheetRoot_analytic_real hw he
    filter_upwards [(graphSpectral_continuousAt (p,(0,0)) hp.1 hp.2.1).tendsto.eventually ha.eventually_analyticAt] with t ht _ _ _
    exact ht

abbrev PairPhaseParameters := (GraphBase × GraphBase) × (ℝ × ℝ)
def pairLeft (t : PairPhaseParameters) : PhaseParameters := (t.1.1,t.2)
def pairRight (t : PairPhaseParameters) : PhaseParameters := (t.1.2,t.2)

theorem graph_pair_nonvanishing_near {p q : GraphBase} (hp : graphBaseAdmitted p) (hq : graphBaseAdmitted q) :
    ∀ᶠ t : PairPhaseParameters in 𝓝 ((p,q),(0,0)), 0≤t.2.1 → 0≤t.2.2 → 0<t.2.1+t.2.2 →
      1-graphTransfer (pairLeft t)*graphTransfer (pairRight t)≠0 := by
  let o : PairPhaseParameters := ((p,q),(0,0))
  have hl : Continuous pairLeft := by unfold pairLeft; fun_prop
  have hr : Continuous pairRight := by unfold pairRight; fun_prop
  have h1 := (graph_transfer_continuous_zero p hp).comp_of_eq hl.continuousAt (show pairLeft o=(p,(0,0)) from rfl)
  have h2 := (graph_transfer_continuous_zero q hq).comp_of_eq hr.continuousAt (show pairRight o=(q,(0,0)) from rfl)
  by_cases h : graphTransfer (pairLeft o)*graphTransfer (pairRight o)=1
  · change sheetRoot (graphSpectral (p,(0,0)))*sheetRoot (graphSpectral (q,(0,0)))=1 at h
    rw [graph_zero_spectral,graph_zero_spectral] at h
    obtain ⟨hA,hB⟩ := boundary_reciprocal_roots (w:=p.1-Real.cos p.2.2) (z:=q.1-Real.cos q.2.2)
      (by linarith [hp.1,Real.cos_le_one p.2.2]) (by linarith [hq.1,Real.cos_le_one q.2.2]) h
    have hL := (hl.tendsto o).eventually (graph_endpoint_inside hp hA)
    have hR := (hr.tendsto o).eventually (graph_endpoint_inside hq hB)
    filter_upwards [hL,hR] with t hL hR hv hy hs
    have hn : ‖graphTransfer (pairLeft t)*graphTransfer (pairRight t)‖<1 := by
      rw [norm_mul]
      calc _ ≤ 1*‖graphTransfer (pairRight t)‖ := mul_le_mul_of_nonneg_right (hL hv hy hs).2.le (norm_nonneg _)
           _ < 1 := by simpa using (hR hv hy hs).2
    intro he
    have hval := (sub_eq_zero.mp he).symm
    simp [hval] at hn
  · have hh := (h1.mul h2).eventually_ne h
    filter_upwards [hh] with t ht _ _ _ he
    exact ht (sub_eq_zero.mp he).symm

theorem compact_graph_nonvanishing {K : Set GraphBase} (hK : IsCompact K) (hA : ∀ p∈K, graphBaseAdmitted p) :
    ∃ ε>0, ∀ p∈K, ∀ q∈K, ∀ v∈Icc 0 ε, ∀ y∈Icc 0 ε, 0<v+y →
      AnalyticAt ℂ sheetRoot (graphSpectral (p,(v,y))) ∧ 1-(graphTransfer (p,(v,y)))^2≠0 ∧
      1-graphTransfer (p,(v,y))*graphTransfer (q,(v,y))≠0 := by
  let P := fun s : GraphBase × GraphBase => fun v y (_ : ℝ) => 0<v+y →
    AnalyticAt ℂ sheetRoot (graphSpectral (s.1,(v,y))) ∧ 1-graphTransfer (s.1,(v,y))*graphTransfer (s.2,(v,y))≠0
  have hlocal (s : GraphBase × GraphBase) (hs : s∈K ×ˢ K) :
      ∃ a>0, ∀ᶠ t : PairPhaseParameters in 𝓝 (s,(0,0)), 0≤t.2.1 → 0≤t.2.2 → P t.1 t.2.1 t.2.2 a := by
    have hL : Continuous pairLeft := by unfold pairLeft; fun_prop
    have h := (hL.tendsto (s,(0,0))).eventually (graph_root_analytic_near (hA _ hs.1))
    refine ⟨1,zero_lt_one,?_⟩
    filter_upwards [h,graph_pair_nonvanishing_near (hA _ hs.1) (hA _ hs.2)] with t h1 h2 hv hy hi
    exact ⟨h1 hv hy hi,h2 hv hy hi⟩
  obtain ⟨ε,hε,a,ha,hU⟩ := compact_two_parameter_estimate P (hK.prod hK) (fun _ _ _ _ _ _ _ _ h => h) hlocal
  refine ⟨ε,hε,?_⟩
  intro p hp q hq v hv y hy hs
  obtain ⟨h1,h2⟩ := hU (p,q) ⟨hp,hq⟩ v hv y hy hs
  exact ⟨h1,by simpa [pow_two] using (hU (p,p) ⟨hp,hp⟩ v hv y hy hs).2,h2⟩

end
end LinIsing.ISO
