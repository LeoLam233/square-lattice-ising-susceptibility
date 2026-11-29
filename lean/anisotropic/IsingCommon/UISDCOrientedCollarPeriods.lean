import IsingCommon.UISDCOrientedCollarCharts

/-! The complete normalized first period on the opposite side, with its specified complex half-power, original auxiliary variables, holomorphic lower head and true differentiated remainder. -/
namespace LinIsing.UISDC.Orientation
noncomputable section
open Set Filter Metric Complex Collar Noncollinear
open scoped Topology ComplexConjugate
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

def upperScaled {d : ℕ} (F : Family d) (n : ℕ) (b ε : ℝ) (η : Fin d→ℂ) : ℂ :=
  let k:=⌊Negative.alpha n⌋₊
  let v:=(k:ℝ)+1-Negative.alpha n
  ((ε:ℂ)*I)^(v:ℂ)*iteratedDeriv k (fun z=>coeff F n z η) ((b:ℂ)+ε*I)

theorem center_lower_open {d : ℕ} {F : Family d} {r : ℝ} {U : Set (ParameterPoint d)}
    (hs : lowerStrip F.a F.b r ×ˢ parameterSet F ⊆ U) {b ε : ℝ} (hb : b∈Icc F.a F.b)
    (he : ε∈Ioo 0 r) {η : Fin d→ℂ} (hη : η∈parameterSet F) :
    ((b:ℂ)-ε*I,η)∈lowerOpen U := by
  have e : conj ((b:ℂ)-ε*I)=(b:ℂ)+ε*I:=by simp
  refine ⟨hs ⟨?_,hη⟩,?_⟩
  · change (conj ((b:ℂ)-ε*I)).re∈Icc F.a F.b ∧ (conj ((b:ℂ)-ε*I)).im∈Icc 0 r
    simpa only [e,add_re,ofReal_re,mul_I_re,ofReal_im,neg_zero,add_zero,add_im,mul_I_im,zero_add] using
      And.intro hb (show ε∈Icc 0 r from ⟨he.1.le,he.2.le⟩)
  · change ((b:ℂ)-ε*I).im<0
    simpa using he.1

theorem scaled_reflection {d : ℕ} (F : Family d) {r : ℝ} {U : Set (ParameterPoint d)}
    (hU : IsOpen U) (hs : lowerStrip F.a F.b r ×ˢ parameterSet F ⊆ U)
    (hm : ∀ p∈U,0<endpoint F.negativeEndpoint*((reflectedCollar F).chart (conj p.1) (star p.2)).im)
    (n : ℕ) {b ε : ℝ} (hb : b∈Icc F.a F.b) (he : ε∈Ioo 0 r)
    {η : Fin d→ℂ} (hη : η∈parameterSet F) :
    lowerScaled F n b ε η=conj (upperScaled (reflectedCollar F) n b ε (star η)) := by
  let k:=⌊Negative.alpha n⌋₊
  let v:=(k:ℝ)+1-Negative.alpha n
  let u:=(ε:ℂ)*I
  have hu : conj u= -u := by simp [u]
  have hcut : u.arg≠Real.pi:=fun h=> he.1.ne' (by simpa [u] using (arg_eq_pi_iff.mp h).2)
  have hp : (-u)^(v:ℂ)=conj (u^(v:ℂ)):=by
    rw [←hu,conj_cpow _ _ hcut,conj_ofReal]
  have h:=lower_coeff_mixed F hU hm n [] k (center_lower_open hs hb he hη)
  change iteratedDeriv k (fun z=>coeff F n z η) ((b:ℂ)-u)=
    conj (iteratedDeriv k (fun z=>coeff (reflectedCollar F) n z (star η)) (conj ((b:ℂ)-u))) at h
  have ep : conj ((b:ℂ)-u)=(b:ℂ)+u:=by rw [map_sub,conj_ofReal,hu,sub_neg_eq_add]
  change (-u)^(v:ℂ)*iteratedDeriv k (fun z=>coeff F n z η) ((b:ℂ)+ -u)=_
  rw [←sub_eq_add_neg,h,ep,hp,←map_mul]
  rfl

theorem scaled_parameter_reflection {d : ℕ} (F : Family d) {r : ℝ} {U : Set (ParameterPoint d)}
    (hU : IsOpen U) (hs : lowerStrip F.a F.b r ×ˢ parameterSet F ⊆ U)
    (hm : ∀ p∈U,0<endpoint F.negativeEndpoint*((reflectedCollar F).chart (conj p.1) (star p.2)).im)
    (n : ℕ) {b ε : ℝ} (hb : b∈Icc F.a F.b) (he : ε∈Ioo 0 r)
    (L : List (Fin d)) {η : Fin d→ℂ} (hη : η∈parameterSet F) :
    parameterDerivative L (lowerScaled F n b ε) η=
      conj (parameterDerivative L (upperScaled (reflectedCollar F) n b ε) (star η)) := by
  have hp:IsOpen (parameterSet F):=isOpen_set_pi finite_univ (fun _ _=>isOpen_ball)
  have q:=lower_mixed_eq (f:=fun _=>lowerScaled F n b ε) (g:=fun _=>upperScaled (reflectedCollar F) n b ε)
    (U:=Prod.snd ⁻¹' parameterSet F) (hp.preimage continuous_snd)
    (fun _ hx=>scaled_reflection F hU hs hm n hb he hx) L 0 (p:=((0:ℂ),η)) hη
  simpa only [mixedDerivative,iteratedDeriv_zero] using q

theorem upper_mixed_jets : upperMixedTarget := by
  intro d F hF K hK hKP b hb m hm
  exact physical_scaled_mixed_bound F hF hK hKP hb m hm

theorem lower_periods : lowerPeriodsTarget := by
  intro d F hF K hK hKP p a hp hod ha hap odd hsign
  dsimp only
  intro hb
  let G:=reflectedCollar F
  let K':=star '' K
  let φ:=2*Real.pi*a/p
  let b:=Real.cos φ
  let n:=if odd then p else 2*p
  let k:=⌊Negative.alpha n⌋₊
  have hKG : K'⊆parameterSet G := by
    rintro _ ⟨η,hη,rfl⟩
    exact star_collar_parameter F (hKP hη)
  have kmap {η : Fin d→ℂ} (hη : η∈K) : star η∈K' := mem_image_of_mem star hη
  have hG:=mirror_collar_admissible hF
  have hK':IsCompact K':=hK.image continuous_star
  obtain ⟨hnz,hlim,hhead,C,hC,δ,hδ,htail⟩:=manuscript_positive_even_periods d G hG K' hK' hKG p a hp hod ha hap odd hsign hb
  obtain ⟨r,hr,U,hU,hs,hm⟩:=collar_comparison_region hF
  have hN : 2≤n := by cases odd <;> simp [n] <;> have h:=hp.two_le <;> omega
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro η hη
    exact (map_ne_zero_iff _ (RingHom.injective _)).mpr (hnz _ (kmap hη))
  · change TendstoUniformlyOn (fun (ε : ℝ) η=>upperScaled G n b ε η) (fun η=>Targets.leadingPeriod G η n φ) (𝓝[>] 0) K' at hlim
    rw [Metric.tendstoUniformlyOn_iff] at hlim ⊢
    intro e he
    filter_upwards [hlim e he,Ioo_mem_nhdsGT hr] with ε hε hsmall
    intro η hη
    change dist (conj (Targets.leadingPeriod G (star η) n φ)) (lowerScaled F n b ε η)<e
    rw [scaled_reflection F hU hs hm n hb hsmall (hKP hη),dist_conj_conj]
    exact hε _ (kmap hη)
  · intro η hη m hm' hmn hpar
    have hu : ((b:ℂ),η)∈U:= hs ⟨by change (conj (b:ℂ)).re∈Icc F.a F.b ∧ (conj (b:ℂ)).im∈Icc 0 r; simpa using And.intro hb (show (0:ℝ)∈Icc 0 r from ⟨le_rfl,hr.le⟩),hKP hη⟩
    exact lower_head F hU hm hu (hhead _ (kmap hη) m hm' hmn hpar)
  · refine ⟨C,hC,min δ r,lt_min hδ hr,?_⟩
    intro η hη ε he
    have ht:=lower_tail_mixed F hU hm (n+2) [] k
      (center_lower_open hs hb ⟨he.1,he.2.trans_le (min_le_right _ _)⟩ (hKP hη))
    change iteratedDeriv k (fun z=>mixedTail F (n+2) z η) ((b:ℂ)-ε*I)=
      conj (iteratedDeriv k (fun z=>mixedTail G (n+2) z (star η)) (conj ((b:ℂ)-ε*I))) at ht
    change ‖iteratedDeriv k (fun z=>mixedTail F (n+2) z η) ((b:ℂ)-ε*I)‖≤C
    rw [ht,norm_conj,show conj ((b:ℂ)-ε*I)=(b:ℂ)+ε*I by simp]
    exact htail _ (kmap hη) ε ⟨he.1,he.2.trans_le (min_le_left _ _)⟩
  · have mpos : 0<n-1 := by omega
    have hn : n-1+1=n := by omega
    obtain ⟨δ',hδ',ρ,hρ,M,hM,H⟩:=physical_scaled_mixed_bound G hG hK' hKG hb (n-1) mpos
    rw [hn] at H
    refine ⟨min δ' r,lt_min hδ' hr,ρ,hρ,M,hM,?_⟩
    intro L η hη ε he
    change ‖parameterDerivative L (lowerScaled F n b ε) η‖≤_
    rw [scaled_parameter_reflection F hU hs hm n hb ⟨he.1,he.2.trans_le (min_le_right _ _)⟩ L (hKP hη),norm_conj]
    exact H L _ (kmap hη) ε ⟨he.1,he.2.trans_le (min_le_left _ _)⟩

end
end LinIsing.UISDC.Orientation
