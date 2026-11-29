import IsingCommon.UISDCConjugateAngular
import IsingCommon.UISDCManuscriptPhysicalPeriods
import IsingCommon.UISDCPositiveParameterCauchy

/-! The opposite noncollinear side of §7.2 on the original parameter polydisk. A single neighborhood identifies every physical coefficient and the actual parity tails as complex germs; the boundary values themselves are supplied by their one-sided extensions. -/
namespace LinIsing.UISDC.Orientation
noncomputable section
open Set Filter Metric Complex Noncollinear
open scoped Topology ComplexConjugate
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

theorem reflected_collar_parameter {d : ℕ} (F : Collar.Family d) (η : Fin d→ℂ) :
    η ∈ Collar.parameterSet (reflectedCollar F) ↔ star η ∈ Collar.parameterSet F := by
  have hdist (i) : dist (η i) ((reflectedCollar F).center i)=dist ((star η) i) (F.center i) := by
    change dist (η i) (conj (F.center i))=dist (conj (η i)) (F.center i)
    rw [←Complex.dist_conj_conj (η i) (conj (F.center i)),conj_conj]
  simp only [Collar.parameterSet,Set.mem_pi,Set.mem_univ,true_implies,Metric.mem_ball,hdist]
  rfl

theorem star_collar_parameter {d : ℕ} (F : Collar.Family d) {η : Fin d→ℂ}
    (h : η∈Collar.parameterSet F) : star η∈Collar.parameterSet (reflectedCollar F) :=
  (reflected_collar_parameter F _).mpr (by simpa only [star_star] using h)

theorem mirror_collar_admissible {d : ℕ} {F : Collar.Family d} (H : lowerCollarAdmissible F) :
    Collar.Admissible (reflectedCollar F) := by
  obtain ⟨ha,hab,hb,hr,⟨U,hU,hsub,hd,C,hC⟩,β,hβ,hm⟩:=H
  have hpar : MapsTo star (Collar.parameterSet (reflectedCollar F)) (Collar.parameterSet F) :=
    fun x hx=>(reflected_collar_parameter F x).mp hx
  have hcl:=hpar.closure continuous_star
  refine ⟨ha,hab,hb,hr,⟨star ⁻¹' U,hU.preimage continuous_star,?_,?_,C,?_⟩,β,hβ,?_⟩
  · rintro ⟨z,η⟩ ⟨⟨b,hb,rfl⟩,hη⟩
    exact hsub ⟨⟨b,hb,(conj_ofReal b).symm⟩,hcl hη⟩
  · intro z hz
    have h:=(hd.differentiableAt (hU.mem_nhds hz)).star_star
    change DifferentiableWithinAt ℂ (star∘(fun w : ℂ×(Fin d→ℂ)=>F.chart w.1 w.2)∘star) _ z
    simpa only [star_star] using h.differentiableWithinAt
  · intro z hz
    change ‖conj (F.chart (conj z.1) (star z.2))‖≤C
    rw [norm_conj]
    exact hC (star z) hz
  · intro b hb η hη
    have hb':=hm b hb (star η) (hpar hη)
    change β ≤ (if F.negativeEndpoint then -1 else 1 : ℝ) * (conj (F.chart (conj (b:ℂ)) (star η))).im
    rw [conj_ofReal,conj_im,mul_neg]
    exact le_neg.mpr hb'

/-- An open neighborhood and common height, independent of N, the derivative and the original parameter. -/
theorem collar_comparison_region {d : ℕ} {F : Collar.Family d} (hF : lowerCollarAdmissible F) :
    ∃ r>(0:ℝ), ∃ U : Set (ParameterPoint d), IsOpen U ∧
    lowerStrip F.a F.b r ×ˢ Collar.parameterSet F ⊆ U ∧
    ∀ p∈U,0<endpoint F.negativeEndpoint*((reflectedCollar F).chart (conj p.1) (star p.2)).im := by
  let G:=reflectedCollar F
  have hG:=mirror_collar_admissible hF
  obtain ⟨β,hβ,V,hV,hbase,hm⟩:=closed_family_margin hG
  obtain ⟨r,hr,_,hR⟩:=common_thermal_rectangle hG hV hbase
  refine ⟨r,hr,star ⁻¹' V,hV.preimage continuous_star,?_,fun p hp=>hβ.trans_le (hm (star p) hp)⟩
  rintro ⟨z,η⟩ ⟨hz,hη⟩
  change conj z∈Collar.strip F.a F.b r at hz
  have hrect : conj z∈Transfer.closedRectangle (G.a-r) (G.b+r) r := by
    change (conj z).re∈Icc (F.a-r) (F.b+r) ∧ 0≤(conj z).im ∧ (conj z).im≤r
    exact ⟨⟨(sub_le_self _ hr.le).trans hz.1.1,hz.1.2.trans (le_add_of_nonneg_right hr.le)⟩,hz.2⟩
  exact hR (star η) (subset_closure (star_collar_parameter F hη)) (conj z) hrect (conj z) (mem_closedBall_self hr.le)

theorem original_coeff_reflect {d : ℕ} (F : Collar.Family d) (N : ℕ) {z : ℂ} {η : Fin d→ℂ}
    (hz : z.im < 0) (hb : 0<endpoint F.negativeEndpoint*((reflectedCollar F).chart (conj z) (star η)).im) :
    Collar.coeff F N z η=conj (Collar.coeff (reflectedCollar F) N (conj z) (star η)) := by
  let B:=(reflectedCollar F).chart (conj z) (star η)
  have hB : B.im≠0 := by intro h;rw [show ((reflectedCollar F).chart (conj z) (star η)).im=0 from h,mul_zero] at hb;exact (lt_irrefl _ hb)
  have hW (q : ℝ) : 0<(conj z+B*(Angular.kernelSign F.negativeEndpoint-(Real.cos q:ℂ))).im := by
    have H:=upper_real_W (neg:=F.negativeEndpoint) (h:=(conj z)) (B:=B) (by simpa only [conj_im,neg_pos] using hz) hb q
    have e : (endpoint F.negativeEndpoint:ℂ)=Angular.kernelSign F.negativeEndpoint := by cases F.negativeEndpoint <;> norm_num [endpoint,Angular.kernelSign]
    simpa only [Noncollinear.W,e,ofReal_cos] using H
  have H:=actual_noncollinear_conjugation N F.negativeEndpoint (-F.logSheet) (conj z) B hB hW
  simpa only [Collar.coeff,reflectedCollar,B,star_star,conj_conj,neg_neg] using H

theorem original_tail_reflect {d : ℕ} (F : Collar.Family d) (n : ℕ) {z : ℂ} {η : Fin d→ℂ}
    (hz : z.im<0) (hb : 0<endpoint F.negativeEndpoint*((reflectedCollar F).chart (conj z) (star η)).im) :
    Collar.mixedTail F n z η=conj (Collar.mixedTail (reflectedCollar F) n (conj z) (star η)) := by
  classical
  unfold Collar.mixedTail Collar.tail
  rw [Complex.conj_tsum]
  apply tsum_congr
  intro N
  split_ifs
  · exact original_coeff_reflect F N hz hb
  · exact (map_zero _).symm

/-- The open set, including nearby auxiliary parameters, is what permits differentiation of the original integrals. -/
theorem lower_mixed_eq {d : ℕ} {f g : ℂ→(Fin d→ℂ)→ℂ} {U : Set (ParameterPoint d)}
    (ho : IsOpen U) (H : ∀ p∈U,f p.1 p.2=conj (g (conj p.1) (star p.2)))
    (I : List (Fin d)) (j : ℕ) {p : ParameterPoint d} (hp : p∈U) :
    Collar.mixedDerivative I j f p.1 p.2=conj (Collar.mixedDerivative I j g (conj p.1) (star p.2)) :=
  (eqOn_mixed_jet (g:=fun z η=>conj (g (conj z) (star η))) ho H I j hp).trans
    (reflected_mixed_derivative I j g p.1 p.2)

def lowerOpen {d : ℕ} (U : Set (ParameterPoint d)) : Set (ParameterPoint d) := U∩{p | p.1.im<0}

theorem isOpen_lowerOpen {d : ℕ} {U : Set (ParameterPoint d)} (hU : IsOpen U) : IsOpen (lowerOpen U) :=
  hU.inter (isOpen_lt (continuous_im.comp continuous_fst) continuous_const)

theorem lower_coeff_mixed {d : ℕ} (F : Collar.Family d) {U : Set (ParameterPoint d)}
    (hU : IsOpen U) (hm : ∀ p∈U,0<endpoint F.negativeEndpoint*((reflectedCollar F).chart (conj p.1) (star p.2)).im)
    (N : ℕ) (L : List (Fin d)) (j : ℕ) {p : ParameterPoint d} (hp : p∈lowerOpen U) :
    Collar.mixedDerivative L j (Collar.coeff F N) p.1 p.2=
      conj (Collar.mixedDerivative L j (Collar.coeff (reflectedCollar F) N) (conj p.1) (star p.2)) :=
  lower_mixed_eq (isOpen_lowerOpen hU) (fun w hw=>original_coeff_reflect F N hw.2 (hm w hw.1)) L j hp

theorem lower_tail_mixed {d : ℕ} (F : Collar.Family d) {U : Set (ParameterPoint d)}
    (hU : IsOpen U) (hm : ∀ p∈U,0<endpoint F.negativeEndpoint*((reflectedCollar F).chart (conj p.1) (star p.2)).im)
    (n : ℕ) (L : List (Fin d)) (j : ℕ) {p : ParameterPoint d} (hp : p∈lowerOpen U) :
    Collar.mixedDerivative L j (Collar.mixedTail F n) p.1 p.2=
      conj (Collar.mixedDerivative L j (Collar.mixedTail (reflectedCollar F) n) (conj p.1) (star p.2)) :=
  lower_mixed_eq (isOpen_lowerOpen hU) (fun w hw=>original_tail_reflect F n hw.2 (hm w hw.1)) L j hp

theorem lower_head {d : ℕ} (F : Collar.Family d) {U : Set (ParameterPoint d)} (ho : IsOpen U)
    (hm : ∀ p∈U,0<endpoint F.negativeEndpoint*((reflectedCollar F).chart (conj p.1) (star p.2)).im)
    {b : ℝ} {η : Fin d→ℂ} (hu : ((b:ℂ),η)∈U) {N : ℕ}
    (H : Collar.upperLocalHolomorphic (fun h=>Collar.coeff (reflectedCollar F) N h (star η)) b) :
    lowerLocalHolomorphic (fun z=>Collar.coeff F N z η) b := by
  obtain ⟨V,hV,hb,g,hg,he⟩:=H
  let T := (conj ⁻¹' V) ∩ (fun z : ℂ=>(z,η)) ⁻¹' U
  have hT : IsOpen T := (hV.preimage continuous_conj).inter (ho.preimage (continuous_id.prodMk continuous_const))
  refine ⟨T,hT,⟨by simpa using hb,hu⟩,conj∘g∘conj,?_,?_⟩
  · intro z hz
    exact (differentiableAt_conj_conj_iff.mpr (hg.differentiableAt (hV.mem_nhds hz.1))).differentiableWithinAt
  · intro z hz
    change conj (g (conj z))=Collar.coeff F N z η
    rw [original_coeff_reflect F N hz.2 (hm _ hz.1.2)]
    exact congrArg conj (he (x:=conj z) ⟨hz.1.1,by change 0<(conj z).im; simpa only [conj_im,neg_pos] using (show z.im<0 from hz.2)⟩)

end
end LinIsing.UISDC.Orientation
