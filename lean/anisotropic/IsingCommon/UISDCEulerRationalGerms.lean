import IsingCommon.UISDCEulerRationalPolynomial
import IsingCommon.UISDCEulerPhysical

/-! Lines 2816–2836. Every relation over the genuine field C(Kx,Ky)
is considered wherever its finitely many denominators are defined.
The base point may lie on a polar curve, or even on the common
transverse factor of all cleared coefficients. -/
namespace LinIsing.UISDC.Euler
noncomputable section
open Set Filter MvPolynomial Targets
open scoped Topology BigOperators

theorem fraction_value_independent {a b c d : CouplingRing} (hb : b≠0) (hd : d≠0)
    (h : algebraMap CouplingRing CouplingField a / algebraMap CouplingRing CouplingField b =
      algebraMap CouplingRing CouplingField c / algebraMap CouplingRing CouplingField d)
    (k : Coupling) (hb' : eval (coordinateValues k) b≠0) (hd' : eval (coordinateValues k) d≠0) :
    eval (coordinateValues k) a/eval (coordinateValues k) b=
      eval (coordinateValues k) c/eval (coordinateValues k) d := by
  have inj:=IsFractionRing.injective CouplingRing CouplingField
  have cross:= (div_eq_div_iff ((map_ne_zero_iff _ inj).mpr hb) ((map_ne_zero_iff _ inj).mpr hd)).mp h
  have cross' : a*d=c*b:=inj (by simpa only [map_mul] using cross)
  exact (div_eq_div_iff hb' hd').mpr (by simpa only [map_mul] using congrArg (eval (coordinateValues k)) cross')

/-- Nonzero rational-coefficient polynomial identity on some neighborhood
at every point where its coefficient representatives are defined. -/
def hasRationalRadialRelation (f : Coupling→ℂ) (q : Coupling) : Prop :=
  ∃ r : ℕ,∃ P : MvPolynomial (Fin (r+1)) CouplingField,P≠0 ∧
    ∃ num den,coefficientFractions P num den ∧
    ∀ᶠ k in 𝓝 q,(∀ m∈P.support,eval (coordinateValues k) (den m)≠0) →
      rationalEvaluation P num den k (radialJets f (r+1) k)=0

theorem polynomial_frequently_regular {A : CouplingRing} (hA : A≠0) (q : Coupling) :
    ∃ᶠ k in 𝓝 q, eval (coordinateValues k) A≠0 := by
  by_contra hn
  have hz : ∀ᶠ k in 𝓝 q,eval (coordinateValues k) A=0 := by
    simpa only [not_frequently,not_not] using hn
  have H := RealLattice.bidisk_propagation (D:=(univ : Set Coupling)) isOpen_univ isPreconnected_univ
    (joint_polynomial_holomorphic (a:=coordinateValues) (fun i=>by
      fin_cases i
      · exact differentiable_fst.differentiableOn
      · exact differentiable_snd.differentiableOn) A)
    (differentiableOn_const (c:=0)) (mem_univ q) hz
  apply hA
  apply MvPolynomial.funext
  intro w
  obtain ⟨k,rfl⟩:=coordinate_values_surjective w
  simpa only [map_zero] using H (mem_univ k)

theorem rational_radial_impossible {D : Set Coupling} (ho : IsOpen D) {f : Coupling→ℂ}
    (hf : DifferentiableOn ℂ f D) {q : Coupling} (hq : q∈D)
    (ht : radialTranscendentalAt f q) : ¬hasRationalRadialRelation f q := by
  classical
  rintro ⟨r,P,hP,num,den,hfra,hrel⟩
  let Q:=flattenedRelation P num den
  let A:=∏ m∈P.support,den m
  have hA : A≠0:=Finset.prod_ne_zero_iff.mpr fun m hm=>(hfra m hm).1
  have hc : ∀ i, DifferentiableOn ℂ (fun k=>radialTuple f (r+1) k i) D := by
    intro i
    induction i using Fin.cases with
    | zero => exact differentiable_fst.differentiableOn
    | succ i =>
      induction i using Fin.cases with
      | zero => exact differentiable_snd.differentiableOn
      | succ i => exact euler_iterate_holomorphic ho hf i.val
  have hp:=(joint_polynomial_holomorphic hc Q).continuousOn
  apply ht r Q (flattened_relation_nonzero hP hfra)
  filter_upwards [ho.mem_nhds hq,hrel.eventually_nhds] with x hx he
  change eval (radialTuple f (r+1) x) Q=0
  have H : ∃ᶠ k in 𝓝 x,eval (radialTuple f (r+1) k) Q=0 := by
    apply ((polynomial_frequently_regular hA x).and_eventually he).mono
    intro k hk
    have ha : ∏ m∈P.support, eval (coordinateValues k) (den m)≠0:=by
      simpa only [A,map_prod] using hk.1
    have hd:=Finset.prod_ne_zero_iff.mp ha
    exact (clearing_identity P num den k _ hd).trans (by rw [hk.2 hd,mul_zero])
  exact not_not.mp fun hn=>H ((hp.continuousAt (ho.mem_nhds hx)).eventually_ne hn)

theorem rational_radial_from_fixed_line {D : Set Coupling} (ho : IsOpen D)
    (hc : IsConnected D) {f : Coupling→ℂ} (hf : DifferentiableOn ℂ f D) (ratio : ℝ) {t : ℂ}
    (ht : slice ratio t∈D) (htrans : differentialTranscendentalAt (f∘slice ratio) t) :
    ∀ q∈D,¬hasRationalRadialRelation f q := fun q hq=>
  rational_radial_impossible ho hf hq (radial_transcendence_from_fixed_line ho hc hf ratio ht htrans q hq)

theorem physical_rational_radial (phase : Phase) (q : Coupling) (hq : q∈phaseDomain phase) :
    ¬hasRationalRadialRelation (susceptibility phase) q :=
  rational_radial_impossible (phase_open_connected phase).1 (InteriorSite.susceptibility_differentiable phase)
    hq (physical_radial_transcendence phase q hq)

end
end LinIsing.UISDC.Euler
