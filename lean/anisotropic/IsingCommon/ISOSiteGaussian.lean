import IsingCommon.ISOContourGap
import IsingCommon.ISOPairBound

/-! Compact set of every site slope B/A, and the actual Gaussian
damping of u^A z^B, uniformly over the real energy interval.
The original determinant bound applies on a closed complex tube of
the fixed contour, including all particle numbers. -/
namespace LinIsing.ISO
noncomputable section
open Set Filter Complex Metric
open scoped Topology

def siteCenters (a b : ℝ) : Set (ℝ × ℝ) :=
  {p | p.1∈Icc a b ∧ p.2∈Icc (-(Real.arccos (p.1/2))) 0}

theorem siteCenters_compact (a b : ℝ) : IsCompact (siteCenters a b) := by
  have hclosed : IsClosed (siteCenters a b) :=
    (isClosed_Icc.preimage continuous_fst).inter ((isClosed_le (by fun_prop) continuous_snd).inter
      (isClosed_le continuous_snd continuous_const))
  refine (isCompact_Icc (a:=a) (b:=b) |>.prod (isCompact_Icc (a:=-Real.pi) (b:=0))).of_isClosed_subset hclosed ?_
  intro p hp
  exact ⟨hp.1,⟨(neg_le_neg (Real.arccos_le_pi _)).trans hp.2.1,hp.2.2⟩⟩

theorem siteCenters_interior {a b : ℝ} (ha : 0<a) (hb : b<2) {p : ℝ × ℝ} (hp : p∈siteCenters a b) :
    0<p.1 ∧ p.1<2 ∧ |p.2|<endpointAngle p.1 := by
  obtain ⟨hx,hc⟩ := hp
  have h₀ := ha.trans_le hx.1
  have h₂ := hx.2.trans_lt hb
  have hangle : Real.arccos (p.1/2)<endpointAngle p.1 := by
    unfold endpointAngle; apply Real.arccos_lt_arccos <;> linarith
  refine ⟨h₀,h₂,?_⟩
  rw [abs_of_nonpos hc.2]; linarith [hc.1]

def siteGraphFamily (a b : ℝ) : Set GraphBase :=
  (fun t : (ℝ × ℝ) × ℝ => (t.1.1,t.1.2,t.2)) '' ((siteCenters a b) ×ˢ Icc (-Real.pi) Real.pi)

theorem siteGraphFamily_compact (a b : ℝ) : IsCompact (siteGraphFamily a b) :=
  ((siteCenters_compact a b).prod isCompact_Icc).image (by fun_prop)

theorem siteGraphFamily_admitted {a b : ℝ} (ha : 0<a) (hb : b<2) {p : GraphBase} (hp : p∈siteGraphFamily a b) :
    graphBaseAdmitted p := by
  obtain ⟨⟨q,r⟩,⟨hq,hr⟩,rfl⟩ := hp
  have h := siteCenters_interior ha hb hq
  exact ⟨h.1,h.2.1,h.2.2,abs_le.mpr hr⟩

theorem graph_factor_norm {A B : ℕ} (t : PhaseParameters)
    (hSlope : (A:ℝ)*phaseSlope t.1.1 t.1.2.1=(B:ℝ)) :
    ‖graphTransfer t^A*anglePoint (deformedAngle t.1.1 t.1.2.2 t.1.2.1 t.2.1)^B‖=Real.exp (-(A:ℝ)*continuedGraphDamping t) := by
  let W := graphSpectral t
  let q := deformedAngle t.1.1 t.1.2.2 t.1.2.1 t.2.1
  let h := t.2.1*(contourProfile t.1.1 t.1.2.2-t.1.2.1)
  have hu : ‖graphTransfer t‖=Real.exp (-sheetDamping W) := by
    rw [sheetDamping_eq_log,neg_neg,Real.exp_log (norm_pos_iff.mpr (dispersion_ne_zero (sheetRoot_solves W)))]; rfl
  have hz : ‖anglePoint q‖=Real.exp (-h) := by simp [anglePoint,q,h,deformedAngle,Complex.norm_exp,Complex.mul_re,Complex.mul_im]
  change ‖graphTransfer t^A*anglePoint q^B‖=_
  rw [norm_mul,norm_pow,norm_pow,hu,hz,←Real.exp_nat_mul,←Real.exp_nat_mul,←Real.exp_add]
  congr 1
  change (A:ℝ)*(-sheetDamping W)+(B:ℝ)*(-h)= -(A:ℝ)*(phaseSlope t.1.1 t.1.2.1*t.2.1*(contourProfile t.1.1 t.1.2.2-t.1.2.1)+sheetDamping W)
  rw [←hSlope]; dsimp [h]; ring

theorem site_factor_Gaussian {a b : ℝ} (ha : 0<a) (hb : b<2) :
    ∃ ε>0, ∃ k>0, ∀ x∈Icc a b, ∀ A B : ℕ, 0<A → B≤A → ∃ c∈Icc (-(Real.arccos (x/2))) 0,
      phaseSlope x c=(B:ℝ)/(A:ℝ) ∧ ∀ r : ℝ, |r|≤Real.pi → ∀ v∈Icc 0 ε, ∀ y∈Icc 0 ε,
      ‖graphTransfer ((x,c,r),(v,y))^A*anglePoint (deformedAngle x r c v)^B‖≤Real.exp (-(k*v)*(A:ℝ)*(r-c)^2) := by
  obtain ⟨ε,hε,k,hk,hP⟩ := physical_phase_estimate (siteCenters_compact a b) (fun _ h => siteCenters_interior ha hb h)
  refine ⟨ε,hε,k,hk,?_⟩
  intro x hx A B hA hBA
  have hA' : 0<(A:ℝ) := by exact_mod_cast hA
  have hμ : (B:ℝ)/(A:ℝ)∈Icc 0 1 := ⟨by positivity,(div_le_one hA').mpr (by exact_mod_cast hBA)⟩
  obtain ⟨c,hc,_,hSlope⟩ := site_centers_full_slope (ha.trans_le hx.1) (hx.2.trans_lt hb) hμ
  refine ⟨c,hc,hSlope,?_⟩
  intro r hr v hv y hy
  have he := hP (x,c) ⟨hx,hc⟩ r hr v hv y hy
  have hm : (A:ℝ)*phaseSlope x c=(B:ℝ) := by rw [hSlope]; field_simp
  rw [graph_factor_norm (A:=A) (B:=B) ((x,c,r),(v,y)) hm,Real.exp_le_exp]
  calc
    _ ≤ -(A:ℝ)*(k*(y+v*(r-c)^2)) := mul_le_mul_of_nonpos_left he (neg_nonpos.mpr hA'.le)
    _ ≤ _ := by nlinarith only [mul_nonneg (mul_nonneg hk.le hA'.le) hy.1]

theorem fixed_graph_pair_bound {K : Set GraphBase} (hK : IsCompact K) (hA : ∀ p∈K, graphBaseAdmitted p) :
    ∃ ε>0, ∀ v : ℝ, 0<v → v≤ε → ∃ ρ>0, ∃ C>0, ∀ n : ℕ, ∀ E : ℂ, ∀ q : Fin n → ℂ,
      (∀ i, ∃ p∈K, dist (E,q i) (graphEnergyAngle v p)≤ρ) →
      ‖actualPairs (fun i => transferAt (E,q i)) q‖≤(C*(n:ℝ)^(3/4:ℝ))^n := by
  obtain ⟨ε,hε,_,hG⟩ := physical_contour_gaps hK hA
  refine ⟨ε,hε,?_⟩
  intro v hv hvε
  obtain ⟨ρ,hρ,d,hd,hU⟩ := hG v hv hvε
  let S := graphEnergyAngle v '' K
  have hS : IsCompact S := hK.image_of_continuousOn (fun _ hp => (graphEnergyAngle_continuousAt v (hA _ hp)).continuousWithinAt)
  let T := (fun t : (ℂ × ℂ) × (ℂ × ℂ) => t.1+t.2) '' (S ×ˢ closedBall (0:ℂ × ℂ) ρ)
  have hT : IsCompact T := (hS.prod (isCompact_closedBall _ _)).image (by fun_prop)
  have hmem (z : ℂ × ℂ) : z∈T ↔ ∃ p∈K, dist z (graphEnergyAngle v p)≤ρ := by
    constructor
    · rintro ⟨⟨s,t⟩,⟨⟨p,hp,rfl⟩,ht⟩,rfl⟩
      refine ⟨p,hp,?_⟩; simpa [dist_eq_norm] using ht
    · rintro ⟨p,hp,hdist⟩
      refine ⟨(graphEnergyAngle v p,z-graphEnergyAngle v p),⟨⟨p,hp,rfl⟩,?_⟩,?_⟩
      · simpa [mem_closedBall,dist_eq_norm] using hdist
      · simp
  have hTU : T⊆transferDomain := by
    intro z h
    obtain ⟨p,hp,he⟩ := (hmem z).mp h
    exact (hU p hp p hp z z he he).1
  have hpair (E z w : ℂ) (hz : (E,z)∈T) (hw : (E,w)∈T) : d≤‖1-transferAt (E,z)*transferAt (E,w)‖ := by
    obtain ⟨p,hp,he⟩ := (hmem _).mp hz
    obtain ⟨q,hq,hf⟩ := (hmem _).mp hw
    exact (hU p hp q hq _ _ he hf).2.2
  have hcont : ContinuousOn transferAt transferDomain := fun _ h => (transferAt_analytic h).continuousAt.continuousWithinAt
  have hsol (E z : ℂ) (hz : (E,z)∈transferDomain) : AnalyticAt ℂ (fun q => transferAt (E,q)) z ∧ solvesDispersion (E-cos z) (transferAt (E,z)) :=
    ⟨(transferAt_analytic hz).comp₂ analyticAt_const analyticAt_id,sheetRoot_solves _⟩
  obtain ⟨C,hC,hbound⟩ := physical_pair_bound ℂ inferInstance T transferDomain id (fun E q => transferAt (E,q)) hT transferDomain_open hTU hcont hsol d hd hpair
  exact ⟨ρ,hρ,C,hC,fun n E q h => hbound n E q (fun i => (hmem _).mpr (h i))⟩

end
end LinIsing.ISO
