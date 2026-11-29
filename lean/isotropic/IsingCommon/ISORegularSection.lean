import IsingCommon.ISOPhysicalConstrained
import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-! The gap off all constant double-grid configurations descends to the
physical independent Haar cube even when its dependent final angle
crosses the period seam. Its full original angular Jacobian is Borel and
bounded almost everywhere, uniformly across the original corner sheets. -/
namespace LinIsing.ISO
noncomputable section
open Set Filter Complex Metric MeasureTheory
open scoped Topology BigOperators

theorem principalAngle_at_left : principalAngle (-Real.pi)=Real.pi := by
  have he := toIocMod_periodic Real.two_pi_pos (-Real.pi) (-Real.pi)
  change principalAngle (-Real.pi+2*Real.pi)=principalAngle (-Real.pi) at he
  rw [show -Real.pi+2*Real.pi=Real.pi by ring,principalAngle_eq ⟨by linarith [Real.pi_pos],le_rfl⟩] at he
  exact he.symm

theorem wrapped_collision_implies_independent_constant {m : ℕ} {σ : Sign} {x q : ℝ} (hc : isCollision σ x (m+1) q)
    {a : Fin m → ℝ} (ha : a∈angularCube m) (he : wrappedConstrainedAngles σ a=fun _ => q) :
    a=fun _ => q := by
  have hq : |q|<Real.pi := hc.1.trans_le (Real.arccos_le_pi _)
  funext i
  have hwa : principalAngle (a i)=q := by simpa only [wrappedConstrainedAngles,constrainedAngles,Fin.snoc_castSucc] using congrFun he i.castSucc
  have hw := mem_univ_pi.mp ha i
  rcases eq_or_lt_of_le hw.1 with h|h
  · have h' : a i= -Real.pi := h.symm
    rw [h',principalAngle_at_left] at hwa
    exfalso; linarith [(abs_lt.mp hq).2]
  · rwa [principalAngle_eq ⟨h,hw.2⟩] at hwa

def sectionJoint {m : ℕ} (σ : Sign) (w : ℂ × (Fin m → ℂ)) : ℂ := sectionBulk σ w.1 w.2

theorem physical_regular_section_tube {m : ℕ} (σ : Sign) {x : ℝ} (hx : 0<x) (h₂ : x<2)
    (hno : ∀ θ,onGrid σ (m+1) θ → x≠1+Real.cos θ) :
    ∃ s>0,∀ v∈Ioc 0 s,∀ K : Set (Fin m → ℝ), IsCompact K → K⊆angularCube m →
      (∀ a∈K,∀ q,isCollision σ x (m+1) q → a≠fun _ => q) →
      ∃ ρ>0,∀ a∈K,∀ E∈ball (x:ℂ) ρ,AnalyticAt ℂ (sectionJoint σ) (E,independentGraph σ x v a) := by
  obtain ⟨s,hs,h⟩ := fixed_regular_constrained_graph (σ:=σ) (Nat.succ_pos m) hx h₂ hno
  refine ⟨s,hs,?_⟩
  intro v hv K hK hcube hreg
  let J := fun a : Fin m → ℝ => independentGraph σ x v a
  let S := (fun a => ((x:ℂ),J a)) '' K
  have hJ : Continuous J := (independent_graph_continuous σ hx h₂).comp (continuous_const.prodMk continuous_id)
  have hS : IsCompact S := hK.image (continuous_const.prodMk hJ)
  have hlocal (a : Fin m → ℝ) (ha : a∈K) : AnalyticAt ℂ (sectionJoint σ) ((x:ℂ),J a) := by
    let r := wrappedConstrainedAngles σ a
    have hsub : {r}⊆signedAngleCube σ (m+1) := singleton_subset_iff.mpr (wrapped_constrained_mem σ a)
    have hex : ∀ t∈({r}:Set (Fin (m+1) → ℝ)),∀ q,isCollision σ x (m+1) q → t≠fun _ => q := by
      intro t ht q hq he; rw [mem_singleton_iff.mp ht] at he
      exact hreg a ha q hq (wrapped_collision_implies_independent_constant hq (hcube ha) he)
    obtain ⟨ρ,hρ,_,_,hR⟩ := h v hv {r} (isCompact_singleton) hsub hex
    have hf := (hR r (mem_singleton _) ((x:ℂ),constrainedGraph x v r) (by simpa only [dist_self] using hρ.le)).1
    choose k hk using periodic_constrained_shift σ x v a
    have hi := bulk_analytic_int_periods σ k hf
    have hq : periodicConstrainedGraph σ x v a=(fun i => constrainedGraph x v r i+(k i:ℂ)*(2*(Real.pi:ℂ))) := funext hk
    rw [←hq,periodic_graph_in_section σ x v a] at hi
    have hl : AnalyticAt ℂ (liftedBulkDensity σ) ((x:ℂ),complexSection σ (J a)) := hi
    change AnalyticAt ℂ (fun w : ℂ × (Fin m → ℂ) => liftedBulkDensity σ (w.1,complexSection σ w.2)) ((x:ℂ),J a)
    exact hl.comp₂ analyticAt_fst ((complexSection_analytic σ _).comp analyticAt_snd)
  obtain ⟨ρ,hρ,hR⟩ := hS.exists_cthickening_subset_open (isOpen_analyticAt ℂ (sectionJoint σ))
    (by rintro _ ⟨a,ha,rfl⟩; exact hlocal a ha)
  refine ⟨ρ,hρ,?_⟩
  intro a ha E hE
  apply hR (mem_cthickening_of_dist_le (E,J a) ((x:ℂ),J a) ρ S ⟨a,ha,rfl⟩ ?_)
  simpa only [Prod.dist_eq,dist_self,max_eq_left (dist_nonneg (x:=E) (y:=(x:ℂ)))] using hE.le

def originalGraphJacobian {m : ℕ} (σ : Sign) (x v : ℝ) (a : Fin m → ℝ) : ℂ :=
  complexVolume m (fun j => fderiv ℝ (profileHomotopy σ (periodicContourProfile x)) (Fin.cons v a) (coordinateBasis j.succ))

theorem originalGraphJacobian_measurable {m : ℕ} (σ : Sign) (x v : ℝ) : Measurable (originalGraphJacobian (m:=m) σ x v) := by
  let H := profileHomotopy (m:=m) σ (periodicContourProfile x)
  have he : Continuous (fun a : Fin m → ℝ => (Fin.cons v a : ParameterBox (m+1))) := Continuous.finCons (A:=fun _ : Fin (m+1) => ℝ) continuous_const continuous_id
  exact (complexVolume m).cont.measurable.comp (measurable_pi_iff.mpr (fun j => (measurable_fderiv_apply_const ℝ H (coordinateBasis j.succ)).comp he.measurable))

theorem originalGraphJacobian_ae_bound {m : ℕ} (hm : 0<m) (σ : Sign) {x : ℝ} (hx : 0<x) (h₂ : x<2) (v : ℝ) :
    ∃ M>0,∀ᵐ a : Fin m → ℝ,‖originalGraphJacobian σ x v a‖≤M := by
  obtain ⟨L,hL,hL'⟩ := smoothContourProfile_uniform_deriv x
  let M := (Real.sqrt m)^m*(1+|v| *(L+L))^m
  refine ⟨max 1 M,lt_of_lt_of_le zero_lt_one (le_max_left _ _),?_⟩
  have hsmall : ∀ᶠ δ in 𝓝[>] (0:ℝ),δ<(Real.pi-endpointAngle x)/4 := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by linarith [(endpointAngle_range hx h₂).2]))
  filter_upwards [volume_approximation_ae_eventually hm σ x v (fun _ => 1)] with a ha
  have hev : ∀ᶠ δ in 𝓝[>] (0:ℝ),‖originalGraphJacobian σ x v a‖≤M := by
    filter_upwards [ha,hsmall,self_mem_nhdsWithin] with δ he hδ hp
    have hd (r : ℝ) : |deriv (smoothPeriodicProfile x δ) r|≤L := by
      rw [smoothPeriodicProfile_deriv hx h₂ hp hδ.le]; exact hL' δ hp _
    have hbound := smooth_jacobian_bound σ (smoothPeriodicProfile_smooth hx h₂ hp hδ.le) hL.le hd v a
    simp only [spatialVolume_eq_product,one_mul] at he
    unfold originalGraphJacobian; rw [←he]; exact hbound
  exact (Filter.Eventually.exists hev).choose_spec.trans (le_max_right _ _)

end
end LinIsing.ISO
