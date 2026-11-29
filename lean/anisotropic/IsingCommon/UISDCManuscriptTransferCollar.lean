import IsingCommon.UISDCManuscriptGaussian
import IsingCommon.UISDCLocalTransferRectangle
import IsingCommon.UISDCNoncollinearBranch
import IsingCommon.UISDCLocalInwardDamping
import IsingCommon.UISDCNoncollinearWeight
import IsingCommon.UISDCLocalOddIntegrals
import IsingCommon.UISDCLocalTorusRotation
import IsingCommon.UISDCLocalPhysicalDensity
import IsingCommon.ISOWeightedGraphIntegral
import IsingCommon.UISDCNoncollinearAnalytic
import IsingCommon.UISDCLocalManuscriptTransfer
import IsingCommon.ISOGeometricFlux
import IsingCommon.UISDCBoundaryTargets
import Mathlib.RingTheory.RootsOfUnity.Complex

/-! The noncollinear angular transfer family, its physical accuracy on both signed
collars, and the complete two-sided power sum in the original Haar normalization. -/

/- UISDCNoncollinearCollarGeometry -/

/-! The physical transverse chart has a single signed ellipticity margin
on a neighborhood of the closed larger auxiliary polydisk. Enlarging the
real interval slightly gives a genuine open rectangle even if its
given endpoints coincide. -/
noncomputable section
namespace LinIsing.UISDC.Noncollinear
open Set Filter Metric Complex
open scoped Topology

theorem closed_family_margin {d : ℕ} {F : Collar.Family d} (hF : Collar.Admissible F) :
    ∃ β>0,∃ U : Set (ParameterPoint d),IsOpen U ∧ familyBase F⊆U ∧
      ∀ p∈U,β≤endpoint F.negativeEndpoint*(F.chart p.1 p.2).im := by
  obtain ⟨_,_,_,_,⟨V,hV,hbase,hchart,_⟩,b,hb,hmargin⟩ := hF
  let f := fun x : ParameterPoint d=>endpoint F.negativeEndpoint*(F.chart x.1 x.2).im
  have hf (p) (hp : p∈V) : ContinuousAt f p := continuousAt_const.mul
    (Complex.continuous_im.continuousAt.comp (hchart.differentiableAt (hV.mem_nhds hp)).continuousAt)
  let U := V∩{p | b/2<f p}
  have hU : IsOpen U := by
    apply isOpen_iff_mem_nhds.mpr
    intro p hp
    exact inter_mem (hV.mem_nhds hp.1) ((hf p hp.1).eventually (Ioi_mem_nhds hp.2))
  refine ⟨b/2,half_pos hb,U,hU,?_,fun p hp=>hp.2.le⟩
  rintro ⟨z,η⟩ ⟨⟨t,ht,rfl⟩,hη⟩
  have hv : ((t:ℂ),η)∈V := hbase ⟨⟨t,ht,rfl⟩,hη⟩
  have he : ContinuousAt (fun e=> f ((t:ℂ),e)) η :=
    (hf _ hv).comp (continuous_const.prodMk continuous_id).continuousAt
  have : NeBot (𝓝[Collar.parameterSet F] η) := mem_closure_iff_nhdsWithin_neBot.mp hη
  have h := le_of_tendsto_of_tendsto tendsto_const_nhds (he.tendsto.mono_left nhdsWithin_le_nhds)
    (by filter_upwards [self_mem_nhdsWithin (a:=η) (s:=Collar.parameterSet F)] with e he
        exact hmargin t ht e he)
  exact ⟨hv,(half_lt_self hb).trans_le h⟩

theorem distance_to_interval {a b t r : ℝ} (hab : a≤b) (hr : 0≤r)
    (ht : t∈Icc (a-r) (b+r)) :
    ∃ x∈Icc a b, |t-x|≤r := by
  by_cases h : t<a
  · exact ⟨a,⟨le_rfl,hab⟩,by rw [abs_of_nonpos (sub_nonpos.mpr h.le)];linarith only [ht.1]⟩
  · by_cases h' : b<t
    · exact ⟨b,⟨hab,le_rfl⟩,by rw [abs_of_nonneg (sub_nonneg.mpr h'.le)];linarith only [ht.2]⟩
    · exact ⟨t,⟨le_of_not_gt h,le_of_not_gt h'⟩,by simpa only [sub_self,abs_zero] using hr⟩

/-- The last radius is a complex disk around every point of the larger
rectangle, simultaneously for all auxiliary parameters in the closed set. -/
theorem common_thermal_rectangle {d : ℕ} {F : Collar.Family d} (hF : Collar.Admissible F)
    {V : Set (ParameterPoint d)} (hV : IsOpen V) (hFV : familyBase F⊆V) :
    ∃ r>0,r≤1 ∧ ∀ η∈closure (Collar.parameterSet F),
      ∀ z∈Transfer.closedRectangle (F.a-r) (F.b+r) r,∀ w∈closedBall z r,(w,η)∈V := by
  obtain ⟨t,ht,htV⟩ := (compact_family_base hF).exists_cthickening_subset_open hV hFV
  let r := min 1 (t/4)
  have hr : 0<r := lt_min zero_lt_one (by positivity)
  have hmax : r≤t/4 := min_le_right _ _
  refine ⟨r,hr,min_le_left _ _,?_⟩
  intro η hη z hz w hw
  obtain ⟨x,hx,hxr⟩ := distance_to_interval hF.2.1 hr.le hz.1
  have hzx : dist z (x:ℂ)≤r+r := by
    rw [dist_eq_norm]
    have h := norm_le_abs_re_add_abs_im (z-(x:ℂ))
    rw [sub_re,sub_im,ofReal_re,ofReal_im,sub_zero,abs_of_nonneg hz.2.1] at h
    exact h.trans (add_le_add hxr hz.2.2)
  have hwx : dist w (x:ℂ)≤t := (dist_triangle w z _).trans (by
    have h₁ := (mem_closedBall.mp hw)
    linarith only [h₁,hzx,hmax,hr])
  apply htV
  apply mem_cthickening_of_dist_le (w,η) ((x:ℂ),η) t (familyBase F) ⟨⟨x,hx,rfl⟩,hη⟩
  simpa only [Prod.dist_eq,dist_self,max_eq_left (dist_nonneg : 0≤dist w (x:ℂ))] using hwx

end LinIsing.UISDC.Noncollinear

end

/- UISDCNoncollinearDamping -/

/-! The real part of each actual upper-branch dispersion on an inward
noncollinear collar, with the shortest displacement from either endpoint. -/
namespace LinIsing.UISDC.Noncollinear
noncomputable section
open Set Metric Complex Negative

def baseAngle (neg : Bool) : ℝ := if neg then Real.pi else 0

theorem shifted_cos_difference (neg : Bool) (x : ℝ) :
    endpoint neg-Real.cos (baseAngle neg+x)=endpoint neg*(1-Real.cos x) := by
  cases neg <;> simp [endpoint,baseAngle,Real.cos_add]
  ring

theorem real_angle_im (neg : Bool) (h B : ℂ) (x : ℝ) :
    (W neg h B (baseAngle neg+x:ℝ)).im=h.im+(endpoint neg*B.im)*(1-Real.cos x) := by
  have he : W neg h B (baseAngle neg+x:ℝ)=h+B*((endpoint neg-Real.cos (baseAngle neg+x):ℝ):ℂ) := by
    simp only [W,ofReal_sub,ofReal_cos]
  rw [he,Complex.add_im,Complex.mul_im,ofReal_im,ofReal_re,mul_zero,zero_add,shifted_cos_difference]
  ring

theorem signed_inward_damping (neg : Bool) {β : ℝ} (hβ : 0<β) :
    ∃ c>0,∀ h B : ℂ,0<h.im → h.im≤1 → β≤endpoint neg*B.im →
      ∀ x : ℝ,|x|≤Real.pi → c*(h.im+x^2)≤(arcoshLift (W neg h B (baseAngle neg+x:ℝ))).re := by
  let a := min 1 (β*(2/Real.pi^2))
  let c := min (a/Real.cosh 1) (1/(1+Real.pi^2))
  have ha : 0<a := lt_min zero_lt_one (by positivity)
  have hc : 0<c := lt_min (div_pos ha (Real.cosh_pos _)) (by positivity)
  refine ⟨c,hc,?_⟩
  intro h B hy hy₁ hB x hx
  let g := arcoshLift (W neg h B (baseAngle neg+x:ℝ))
  let S := h.im+x^2
  have hS : 0<S := add_pos_of_pos_of_nonneg hy (sq_nonneg _)
  have hangle : (2/Real.pi^2)*x^2≤1-Real.cos x := by linarith only [Real.cos_le_one_sub_mul_cos_sq hx]
  have hlin : a*S≤(W neg h B (baseAngle neg+x:ℝ)).im := by
    rw [real_angle_im]
    have h₁ := mul_le_mul_of_nonneg_right (min_le_left 1 (β*(2/Real.pi^2))) hy.le
    have h₂ := mul_le_mul_of_nonneg_right (min_le_right 1 (β*(2/Real.pi^2))) (sq_nonneg x)
    have h₃ := mul_le_mul_of_nonneg_left hangle hβ.le
    have h₄ := mul_le_mul_of_nonneg_right hB (sub_nonneg.mpr (Real.cos_le_one x))
    dsimp only [a,S] at *
    linarith only [h₁,h₂,h₃,h₄,mul_add (min 1 (β*(2/Real.pi^2))) h.im (x^2),mul_assoc β (2/Real.pi^2) (x^2)]
  have hW : 0<(W neg h B (baseAngle neg+x:ℝ)).im := (mul_pos ha hS).trans_le hlin
  have hu := (physical_upper_root hW).2.1
  have hg : 0<g.re := by
    rw [←exp_neg_arcoshLift,Complex.norm_exp,Complex.neg_re,Real.exp_lt_one_iff] at hu
    exact neg_lt_zero.mp hu
  have him : (W neg h B (baseAngle neg+x:ℝ)).im≤Real.sinh g.re := by
    have he : (cosh g).im=(W neg h B (baseAngle neg+x:ℝ)).im := congrArg Complex.im (cosh_arcoshLift _)
    rw [←he,imag_cosh_split]
    exact (mul_le_mul_of_nonneg_left (Real.sin_le_one _) (Real.sinh_nonneg_iff.mpr hg.le)).trans_eq (mul_one _)
  by_cases hsmall : g.re≤1
  · have hs := (hlin.trans him).trans (sinh_below_unit hg.le hsmall)
    calc c*S≤(a/Real.cosh 1)*S := mul_le_mul_of_nonneg_right (min_le_left _ _) hS.le
         _=a*S/Real.cosh 1 := by ring
         _≤g.re := (div_le_iff₀ (Real.cosh_pos _)).mpr (by linarith only [hs,mul_comm (Real.cosh 1) g.re])
  · have hs : S≤1+Real.pi^2 := by
      have hh := pow_le_pow_left₀ (abs_nonneg x) hx 2
      rw [sq_abs] at hh
      exact add_le_add hy₁ hh
    calc c*S≤(1/(1+Real.pi^2))*S := mul_le_mul_of_nonneg_right (min_le_right _ _) hS.le
         _≤(1/(1+Real.pi^2))*(1+Real.pi^2) := mul_le_mul_of_nonneg_left hs (by positivity)
         _=1 := div_mul_cancel₀ _ (by positivity)
         _≤g.re := le_of_not_ge hsmall

end
end LinIsing.UISDC.Noncollinear

/- UISDCNoncollinearPeriod -/

/-! The true scalar dispersion, the normalized angular pairs and their
retained quotient descend separately through each angular period. This
permits evaluation at q₀+x even when the representative lies outside
the basic real angle interval. -/
noncomputable section
namespace LinIsing.UISDC.Noncollinear
open Complex Cluster Negative BoundaryJets.Tails
open scoped BigOperators

theorem short_W (neg : Bool) (h B : ℂ) (q : ℝ) :
    W neg h B (transferShortAngle q : ℂ)=W neg h B q := by
  simp only [W,short_cos]

theorem short_rho (neg : Bool) (h B : ℂ) (q : ℝ) :
    rho neg h B (transferShortAngle q : ℂ)=rho neg h B q := by
  simp only [rho,short_W]

theorem short_gamma (neg : Bool) (h B : ℂ) (q : ℝ) :
    gamma neg h B (transferShortAngle q : ℂ)=gamma neg h B q := by
  simp only [gamma,short_W]

theorem short_dividedPair (neg : Bool) (h B : ℂ) (q w : ℝ) :
    dividedPair neg h B (transferShortAngle q : ℂ) (transferShortAngle w : ℂ)=dividedPair neg h B q w := by
  simp only [dividedPair,short_rho]

theorem short_pair (neg : Bool) (h B : ℂ) (q w : ℝ) :
    pair neg h B (transferShortAngle q : ℂ) (transferShortAngle w : ℂ)=pair neg h B q w := by
  simp only [sine_pair,short_pair_sine,short_dividedPair]

theorem short_filled (l k : ℕ) (neg : Bool) (h B logB : ℂ) (q : Fin (l+k)→ℝ) :
    filledNumerator l k neg h B logB (fun i=>(transferShortAngle (q i):ℂ))=
      filledNumerator l k neg h B logB (fun i=>(q i:ℂ)) := by
  simp only [filledNumerator,short_rho,short_pair,short_dividedPair]

theorem short_retained (l k : ℕ) (q : Fin (l+k)→ℝ) :
    retainedZeros l k (fun i=>(transferShortAngle (q i):ℂ))=
      retainedZeros l k (fun i=>(q i:ℂ)) := by
  simp only [retainedZeros,short_pair_sine]

theorem short_numerator {n : ℕ} (neg : Bool) (h B logB : ℂ) (q : Fin n→ℝ) :
    numerator neg h B logB (fun i=>(transferShortAngle (q i):ℂ))=
      numerator neg h B logB (fun i=>(q i:ℂ)) := by
  simp only [numerator,div_pow,short_gamma,short_pair_sine]

end LinIsing.UISDC.Noncollinear

end

/- UISDCNoncollinearTransferRegion -/

/-! A common bound for the *actual* transverse dispersion derivative,
for both signed physical charts and all real angular representatives. -/
noncomputable section
namespace LinIsing.UISDC.Noncollinear
open Set Filter Metric Complex Negative BoundaryJets.Tails
open scoped Topology

def jointGamma {d : ℕ} (F : Collar.Family d) (p : ParameterPoint d × ℂ) : ℂ :=
  gamma F.negativeEndpoint p.1.1 (F.chart p.1.1 p.1.2) p.2

theorem joint_gamma_holomorphic {d : ℕ} (F : Collar.Family d) {p : ParameterPoint d} {q : ℂ}
    (hB : DifferentiableAt ℂ (fun z : ParameterPoint d=>F.chart z.1 z.2) p)
    (hr : AnalyticAt ℂ arcoshLift (W F.negativeEndpoint p.1 (F.chart p.1 p.2) q)) :
    DifferentiableAt ℂ (jointGamma F) (p,q) := by
  have hh : DifferentiableAt ℂ (fun z : ParameterPoint d × ℂ=>z.1.1) (p,q) :=
    differentiableAt_fst.comp _ differentiableAt_fst
  have hb : DifferentiableAt ℂ (fun z : ParameterPoint d × ℂ=>F.chart z.1.1 z.1.2) (p,q) :=
    hB.comp (f:=fun v : ParameterPoint d × ℂ=>v.1) (p,q) differentiableAt_fst
  let w:=fun v : ParameterPoint d × ℂ=>W F.negativeEndpoint v.1.1 (F.chart v.1.1 v.1.2) v.2
  have hd : DifferentiableAt ℂ w (p,q) :=
    hh.add (hb.mul ((differentiableAt_const (endpoint F.negativeEndpoint:ℂ)).sub
      (Complex.differentiable_cos.differentiableAt.comp (p,q) differentiableAt_snd)))
  exact hr.differentiableAt.comp (f:=w) (p,q) hd

theorem compact_gamma_derivative {d : ℕ} (F : Collar.Family d)
    {K V : Set (ParameterPoint d)} (hK : IsCompact K) (hV : IsOpen V) (hKV : K⊆V)
    {Z : Set ℂ} (hZ : IsOpen Z) (hAZ : realAngles⊆Z)
    (hB : ∀ p∈V,DifferentiableAt ℂ (fun z : ParameterPoint d=>F.chart z.1 z.2) p)
    (hr : ∀ p∈V,∀ q∈Z,AnalyticAt ℂ arcoshLift (W F.negativeEndpoint p.1 (F.chart p.1 p.2) q)) :
    ∃ M≥0,∀ p∈K,∀ q : ℝ,
      ‖deriv (fun z=>gamma F.negativeEndpoint z (F.chart z p.2) q) p.1‖≤M := by
  let G := jointGamma F
  let v : ParameterPoint d × ℂ := ((1,0),0)
  have hv : ‖v‖≤1 := by simp [v,Prod.norm_def]
  have hdiff : DifferentiableOn ℂ G (V×ˢZ) := by
    rintro ⟨p,q⟩ ⟨hp,hq⟩
    exact (joint_gamma_holomorphic F (hB p hp) (hr p hp q hq)).differentiableWithinAt
  have hD := holomorphic_partial (hV.prod hZ) hdiff hv
  let Q := K×ˢrealAngles
  have hQ : IsCompact Q := hK.prod (isCompact_Icc.image Complex.continuous_ofReal)
  have hQV : Q⊆V×ˢZ := Set.prod_mono hKV hAZ
  have hc : ContinuousOn (fun y=>fderiv ℂ G y v) Q := hD.continuousOn.mono hQV
  obtain ⟨M,hM⟩ := hQ.bddAbove_image hc.norm
  refine ⟨max 0 M,le_max_left _ _,?_⟩
  intro p hp x
  let q := (transferShortAngle x:ℂ)
  have hq : q∈realAngles := ⟨_,⟨(transferShortAngle_mem x).1.le,(transferShortAngle_mem x).2⟩,rfl⟩
  let e := fun z : ℂ=>((z,p.2),q)
  have he : HasDerivAt e v p.1 := ((hasDerivAt_id p.1).prodMk (hasDerivAt_const _ _)).prodMk (hasDerivAt_const _ _)
  have hg := (joint_gamma_holomorphic F (hB p (hKV hp)) (hr p (hKV hp) q (hAZ hq))).hasFDerivAt
  have hj : deriv (fun z=>gamma F.negativeEndpoint z (F.chart z p.2) q) p.1=fderiv ℂ G (p,q) v :=
    (hg.comp_hasDerivAt_of_eq p.1 he (by rfl)).deriv
  have eq : (fun z=>gamma F.negativeEndpoint z (F.chart z p.2) q)=
      (fun z=>gamma F.negativeEndpoint z (F.chart z p.2) x) := funext (fun z=>short_gamma _ _ _ _)
  rw [←eq,hj]
  exact (hM ⟨(p,q),⟨hp,hq⟩,rfl⟩).trans (le_max_right _ _)

end LinIsing.UISDC.Noncollinear

end

/- UISDCNoncollinearTransferFamily -/

/-! A single compactly controlled thermal and auxiliary neighborhood for
all finite physical arrays before applying the transfer proposition. -/
noncomputable section
namespace LinIsing.UISDC.Noncollinear
open Set Filter Metric Complex Negative BoundaryJets.Tails
open scoped Topology BigOperators

theorem physical_transfer_family {d : ℕ} (F : Collar.Family d) (hF : Collar.Admissible F) :
    ∃ U : Set (ParameterPoint d),IsOpen U ∧ familyBase F⊆U ∧ ∃ β>0,∃ M≥0,∃ κ>0,
      (∀ p∈U,DifferentiableAt ℂ (fun y : ParameterPoint d=>F.chart y.1 y.2) p ∧
        F.chart p.1 p.2∈slitPlane ∧ β≤endpoint F.negativeEndpoint*(F.chart p.1 p.2).im) ∧
      (∀ p∈U,∀ q : ℝ,AnalyticAt ℂ arcoshLift (W F.negativeEndpoint p.1 (F.chart p.1 p.2) q) ∧
        ‖deriv (fun z=>gamma F.negativeEndpoint z (F.chart z p.2) q) p.1‖≤M) ∧
      (∀ p∈U,∀ a b : ℝ,1-rho F.negativeEndpoint p.1 (F.chart p.1 p.2) a*
        rho F.negativeEndpoint p.1 (F.chart p.1 p.2) b≠0) ∧
      ∀ l : ℕ,∃ C>0,∀ k : ℕ,∀ p∈U,∀ q : Fin (l+k)→ℝ,
        ‖filledNumerator l k F.negativeEndpoint p.1 (F.chart p.1 p.2)
          (chosenLog F.logSheet (F.chart p.1 p.2)) (fun i=>(q i:ℂ))‖≤C^(l+k)*Real.exp (-κ*((l+k:ℕ):ℝ)^2) := by
  obtain ⟨β,hβ,V,hV,hbaseV,hsign⟩ := closed_family_margin hF
  obtain ⟨P,Z,hP,hZ,hbaseP,hZr,hchart,κ,hκ,hall⟩ := family_branch_region hF
  have hI := hP.inter hV
  have hbase : familyBase F⊆P∩V := by
    intro p hp
    exact ⟨hbaseP hp,hbaseV hp⟩
  obtain ⟨r,hr,hrsub⟩ := (compact_family_base hF).exists_cthickening_subset_open hI hbase
  let K := cthickening r (familyBase F)
  have hK : IsCompact K := (compact_family_base hF).cthickening
  let U := thickening r (familyBase F)
  have hUK : U⊆K := thickening_subset_cthickening _ _
  have hUP : U⊆P := fun p hp=>(hrsub (hUK hp)).1
  have hUV : U⊆V := fun p hp=>(hrsub (hUK hp)).2
  obtain ⟨_,_,h1⟩ := hall 1
  have hg (p) (hp : p∈P) (q) (hq : q∈Z) : AnalyticAt ℂ arcoshLift
      (W F.negativeEndpoint p.1 (F.chart p.1 p.2) q) :=
    (h1 0 p hp (fun _=>q) (fun _=>hq)).1 0
  obtain ⟨M,hM,hder⟩ := compact_gamma_derivative F hK hP (fun p hp=>(hrsub hp).1)
    hZ hZr (fun p hp=>(hchart p hp).1) hg
  have hshort (x : ℝ) : (transferShortAngle x:ℂ)∈Z :=
    hZr ⟨_,⟨(transferShortAngle_mem x).1.le,(transferShortAngle_mem x).2⟩,rfl⟩
  refine ⟨U,isOpen_thickening,self_subset_thickening hr _,β,hβ,M,hM,κ,hκ,
    fun p hp=>⟨(hchart p (hUP hp)).1,(hchart p (hUP hp)).2,hsign p (hUV hp)⟩,?_,?_,?_⟩
  · intro p hp q
    exact ⟨by simpa only [short_W] using hg p (hUP hp) _ (hshort q), hder p (hUK hp) q⟩
  · intro p hp a b
    let q : Fin (1+1)→ℂ := ![(transferShortAngle a:ℂ),(transferShortAngle b:ℂ)]
    have hq : ∀ i,q i∈Z := by intro i;fin_cases i;exact hshort a;exact hshort b
    simpa [q,short_rho] using (h1 1 p (hUP hp) q hq).2.1 0 1
  · intro l
    obtain ⟨C,hC,hbound⟩ := hall l
    refine ⟨C,hC,?_⟩
    intro k p hp q
    simpa only [short_filled] using (hbound k p (hUP hp)
      (fun i=>(transferShortAngle (q i):ℂ)) (fun i=>hshort (q i))).2.2.2

end LinIsing.UISDC.Noncollinear

end

/- UISDCNoncollinearFactors -/

/-! The divided physical numerator and the single physical logarithm in
the actual transfer inputs. The integer casts just identify
(m+1)+r retained-plus-extra labels with (m+r)+1 particle angles. -/
noncomputable section
namespace LinIsing.UISDC.Noncollinear
open Set Filter Metric Complex Negative BoundaryJets.Tails MeasureTheory
open scoped Topology BigOperators

def retainedIndex (m r : ℕ) : Fin ((m+1)+r) ≃ Fin ((m+r)+1) :=
  finCongr (by omega)

def physicalFactors {d : ℕ} (F : Collar.Family d) (η : Fin d→ℂ) (m r : ℕ)
    (keep : ℕ→Bool) : Transfer.Factors (m+r) where
  gamma := fun _ z x=>gamma F.negativeEndpoint z (F.chart z η) x
  amplitude := fun z q=>if keep (m+r+1) then
    filledNumerator (m+1) r F.negativeEndpoint z (F.chart z η) (chosenLog F.logSheet (F.chart z η))
      (fun i=>(q (retainedIndex m r i):ℂ)) else 0

theorem angles_measurable (n : ℕ) (q₀ θ : ℝ) : Measurable (Transfer.inputAngles n q₀ θ) :=
  measurable_pi_iff.mpr (fun i=>measurable_const.add ((measurable_pi_apply i).comp
    (transferConstrainedAngles_measurable n θ)))

theorem bounded_displacement {n : ℕ} {q : Fin n→ℝ} (hq : q∈fundamentalCube n) (θ : ℝ)
    (i : Fin (n+1)) : |transferConstrainedAngles n θ q i|≤Real.pi := by
  induction i using Fin.lastCases with
  | last => simpa [transferConstrainedAngles] using transferShortAngle_abs_le (θ-∑ j,q j)
  | cast i =>
    have he := hq i (mem_univ i)
    simpa [transferConstrainedAngles] using abs_le.mpr ⟨he.1.le,he.2⟩

theorem scalar_filled_analytic {z : ℂ} {B : ℂ→ℂ} (l k : ℕ) (negative : Bool) (s : ℤ)
    (hc : AnalyticAt ℂ B z) (hs : B z∈slitPlane)
    (hg : ∀ a : ℝ,AnalyticAt ℂ arcoshLift (W negative z (B z) a))
    (hn : ∀ a b : ℝ,1-rho negative z (B z) a*rho negative z (B z) b≠0) (q : Fin (l+k)→ℝ) :
    AnalyticAt ℂ (fun u=>filledNumerator l k negative u (B u) (chosenLog s (B u)) (fun i=>(q i:ℂ))) z := by
  exact filled_analytic l k negative analyticAt_id hc ((hc.clog hs).add analyticAt_const)
    (fun _=>analyticAt_const) (fun i=>hg (q i)) (fun i j=>hn (q i) (q j))

theorem real_filled_continuous (h B L : ℂ) (l k : ℕ) (negative : Bool)
    (hg : ∀ a : ℝ,AnalyticAt ℂ arcoshLift (W negative h B a))
    (hn : ∀ a b : ℝ,1-rho negative h B a*rho negative h B b≠0) :
    Continuous (fun q : Fin (l+k)→ℝ=>filledNumerator l k negative h B L (fun i=>(q i:ℂ))) := by
  apply continuous_iff_continuousAt.mpr
  intro q
  let p := fun x : Fin (l+k)→ℝ=>fun i=>(x i:ℂ)
  have he : Continuous p := continuous_pi (fun i=>Complex.continuous_ofReal.comp (continuous_apply i))
  have ha : AnalyticAt ℂ (fun t : Fin (l+k)→ℂ=>filledNumerator l k negative h B L t) (p q) :=
    filled_analytic l k negative analyticAt_const analyticAt_const analyticAt_const
      (fun i=>(ContinuousLinearMap.proj i : (Fin (l+k)→ℂ) →L[ℂ] ℂ).analyticAt _) (fun i=>hg (q i)) (fun i j=>hn (q i) (q j))
  exact ha.continuousAt.comp he.continuousAt

theorem real_gamma_continuous (neg : Bool) (h B : ℂ)
    (hg : ∀ a : ℝ,AnalyticAt ℂ arcoshLift (W neg h B a)) :
    Continuous (fun x : ℝ=>gamma neg h B x) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  apply (hg x).continuousAt.comp (f:=fun t : ℝ=>W neg h B (t:ℂ))
  unfold W
  fun_prop

theorem scalar_chart_analytic {d : ℕ} (F : Collar.Family d) {U : Set (ParameterPoint d)}
    (hU : IsOpen U) (hf : ∀ p∈U,DifferentiableAt ℂ (fun y : ParameterPoint d=>F.chart y.1 y.2) p)
    {η : Fin d→ℂ} {z : ℂ} (hp : (z,η)∈U) :
    AnalyticAt ℂ (fun w=>F.chart w η) z := by
  let e := fun w : ℂ=>(w,η)
  have ho := hU.preimage (continuous_id.prodMk (continuous_const (y:=η)))
  have h : DifferentiableOn ℂ (fun w=>F.chart w η) (e⁻¹'U) :=
    fun w hw=>((hf _ hw).comp w (differentiableAt_id.prodMk (differentiableAt_const _))).differentiableWithinAt
  exact h.analyticOnNhd ho z hp

end LinIsing.UISDC.Noncollinear

end

/- UISDCTransferMomentum -/

/-! Exact conversion of the physical zero-total-angle Haar integral to the
displacement coordinates of A.3, simultaneously for the zero and pi
endpoints and in every particle order. -/
noncomputable section
namespace LinIsing.UISDC.Noncollinear
open Set Filter MeasureTheory Negative BoundaryJets.Tails
open scoped BigOperators

def rotateIndependent (neg : Bool) {d : ℕ} (x : Fin d→ℝ) : Fin d→ℝ :=
  if neg then independentHalfTurn x else x

def sourceAngles (neg : Bool) (d : ℕ) (x : Fin d→ℝ) : Fin (d+1)→ℝ :=
  Transfer.inputAngles d (baseAngle neg) (Transfer.sourceTheta (d+1) 0 (baseAngle neg)) x

def sameAngularLift (a b : ℝ) : Prop := ∃ k : ℤ,b=a+k • (2*Real.pi)

theorem initial_angle_lift (neg : Bool) (d : ℕ) (x : Fin d→ℝ) (i : Fin d) :
    sameAngularLift (Angular.constrainedAngles 0 x i.castSucc)
      (sourceAngles neg d (rotateIndependent neg x) i.castSucc) := by
  cases neg with
  | false =>
    refine ⟨0,?_⟩
    simp [sourceAngles,rotateIndependent,baseAngle,Transfer.inputAngles,transferConstrainedAngles,Angular.constrainedAngles]
  | true =>
    let k := toIocDiv Real.two_pi_pos (-Real.pi) (x i-Real.pi)
    refine ⟨-k,?_⟩
    simp only [sourceAngles,rotateIndependent,baseAngle,ite_true,Transfer.inputAngles,
      transferConstrainedAngles,Fin.snoc_castSucc,Angular.constrainedAngles,Fin.lastCases_castSucc,
      independentHalfTurn,halfTurn,transferShortAngle_formula,zsmul_eq_mul,Int.cast_neg]
    dsimp only [k]
    ring

theorem all_angle_lifts (neg : Bool) (d : ℕ) (x : Fin d→ℝ) (i : Fin (d+1)) :
    sameAngularLift (Angular.constrainedAngles 0 x i) (sourceAngles neg d (rotateIndependent neg x) i) := by
  induction i using Fin.lastCases with
  | cast j => exact initial_angle_lift neg d x j
  | last =>
    choose k hk using initial_angle_lift neg d x
    obtain ⟨t,ht⟩ := Transfer.total_momentum_lift d 0 (baseAngle neg) (rotateIndependent neg x)
    change (∑ i,sourceAngles neg d (rotateIndependent neg x) i)=_ at ht
    have hq := Angular.constrainedAngles_total 0 x
    rw [Fin.sum_univ_castSucc] at ht hq
    simp_rw [hk,zsmul_eq_mul] at ht
    rw [Finset.sum_add_distrib,←Finset.sum_mul] at ht
    refine ⟨t-∑ i,k i,?_⟩
    rw [zsmul_eq_mul,Int.cast_sub,Int.cast_sum]
    linarith only [ht,hq,mul_sub (2*Real.pi) (t:ℝ) (∑ i,(k i:ℝ)),
      mul_comm ((t:ℝ)-∑ i,(k i:ℝ)) (2*Real.pi),mul_comm (∑ i,(k i:ℝ)) (2*Real.pi)]

theorem same_short_of_lift {a b : ℝ} (h : sameAngularLift a b) :
    transferShortAngle a=transferShortAngle b := by
  obtain ⟨k,rfl⟩ := h
  simp only [transferShortAngle,toIocMod_add_zsmul]

theorem measured_zero_momentum (neg : Bool) (d : ℕ) {P : (Fin (d+1)→ℝ)→ℂ} (hP : Measurable P)
    (hper : ∀ q : Fin (d+1)→ℝ,P (fun i=>transferShortAngle (q i))=P q) :
    (∫ x in fundamentalCube d,P (Angular.constrainedAngles 0 x))=
      ∫ x in fundamentalCube d,P (sourceAngles neg d x) := by
  let f := fun x : Fin d→ℝ=>P (sourceAngles neg d x)
  have hf : Measurable f := hP.comp (measurable_pi_iff.mpr (fun i=>measurable_const.add
    ((measurable_pi_apply i).comp (transferConstrainedAngles_measurable d _))))
  have he (x : Fin d→ℝ) : P (Angular.constrainedAngles 0 x)=f (rotateIndependent neg x) := by
    dsimp only [f]
    rw [←hper (Angular.constrainedAngles 0 x),←hper (sourceAngles neg d (rotateIndependent neg x))]
    congr 1
    exact funext (fun i=>same_short_of_lift (all_angle_lifts neg d x i))
  simp_rw [he]
  cases neg with
  | false => rfl
  | true => exact independentHalfTurn_integral hf

end LinIsing.UISDC.Noncollinear

end

/- UISDCNoncollinearPhysicalKernel -/

/-! On the original physical side the actual constrained susceptibility
integrand has numerator G_N and the original transfer-product ratio,
with its complete anisotropy normalization and unchanged Haar measure. -/
namespace LinIsing.UISDC.Noncollinear
noncomputable section
open Set Complex Negative MeasureTheory
open scoped BigOperators

theorem upper_real_W {neg : Bool} {h B : ℂ} (hy : 0<h.im) (hB : 0<endpoint neg*B.im) (q : ℝ) :
    0<(W neg h B q).im := by
  have he : W neg h B q=h+B*((endpoint neg-Real.cos q:ℝ):ℂ) := by simp only [W,ofReal_sub,ofReal_cos]
  rw [he,Complex.add_im,Complex.mul_im,ofReal_im,ofReal_re,mul_zero,zero_add]
  apply add_pos_of_pos_of_nonneg hy
  cases neg with
  | false =>
    simp only [endpoint,Bool.false_eq_true,ite_false,one_mul] at hB ⊢
    exact mul_nonneg hB.le (sub_nonneg.mpr (Real.cos_le_one _))
  | true =>
    simp only [endpoint,ite_true,neg_one_mul] at hB ⊢
    exact mul_nonneg_of_nonpos_of_nonpos (neg_pos.mp hB).le (sub_nonpos.mpr (Real.neg_one_le_cos _))

theorem original_particle_density (m : ℕ) (neg : Bool) (h B logB : ℂ) (hy : 0<h.im)
    (hB : 0<endpoint neg*B.im) (x : Fin m→ℝ) :
    let q := fun i=>((Angular.constrainedAngles 0 x i):ℂ)
    let Z := ∏ i,exp (-gamma neg h B (q i))
    exp (((m+1:ℕ):ℂ)^2*logB/2)*Angular.coefficientIntegrand m false (fun s=>W neg h B s) x=
      (1+Z)/(1-Z)*numerator neg h B logB q := by
  let q := Angular.constrainedAngles 0 x
  let g := fun i=>gamma neg h B (q i)
  have hu (i) : Angular.root (W neg h B (q i))=exp (-(g i)) :=
    (physical_upper_root (upper_real_W hy hB (q i))).2.2.1.symm
  have hreal (i) : 0<(g i).re := by
    have hv := (physical_upper_root (upper_real_W hy hB (q i))).2.1
    rw [←exp_neg_arcoshLift,Complex.norm_exp,Complex.neg_re,Real.exp_lt_one_iff,neg_lt_zero] at hv
    exact hv
  have hone (i) : Angular.oneBody (Angular.root (W neg h B (q i)))=(sinh (g i))⁻¹ := by
    rw [hu,Angular.oneBody_eq_sinh _ (sinh_nonzero_right (hreal i)),one_div]
  have hpair (i j) : Angular.pair (q i) (q j) (Angular.root (W neg h B (q i))) (Angular.root (W neg h B (q j)))=
      (sin (((q i:ℂ)-(q j:ℂ))/2)/sinh ((g i+g j)/2))^2 := by
    have hp : 0<((g i+g j)/2).re := by rw [Complex.div_ofNat_re,Complex.add_re];exact div_pos (add_pos (hreal i) (hreal j)) (by norm_num)
    rw [hu,hu,Angular.pair_eq_sinh _ _ _ _ (sinh_nonzero_right hp),div_pow,Complex.ofReal_sin]
    push_cast
    rfl
  change exp (((m+1:ℕ):ℂ)^2*logB/2)*
    (((1+1*(∏ i,Angular.root (W neg h B (q i))))/(1-1*(∏ i,Angular.root (W neg h B (q i)))))*
      (∏ i,Angular.oneBody (Angular.root (W neg h B (q i))))*
      (∏ i,∏ j∈Finset.univ.filter (i<·),Angular.pair (q i) (q j) (Angular.root (W neg h B (q i))) (Angular.root (W neg h B (q j)))))=_
  simp_rw [hone,hpair,hu,one_mul,InteriorSite.pair_order]
  dsimp only [numerator,g,q]
  ring

theorem true_noncollinear_integral (m : ℕ) (neg : Bool) (h B logB : ℂ) (hy : 0<h.im)
    (hB : 0<endpoint neg*B.im) : Angular.noncollinearCoefficient (m+1) h B logB neg=
    (((m+1).factorial:ℂ)*(2*(Real.pi:ℂ))^m)⁻¹*
      ∫ x in BoundaryJets.Tails.fundamentalCube m,
        let q := fun i=>((Angular.constrainedAngles 0 x i):ℂ)
        let Z := ∏ i,exp (-gamma neg h B (q i))
        (1+Z)/(1-Z)*numerator neg h B logB q := by
  have he (s : ℝ) : h+B*(Angular.kernelSign neg-(Real.cos s:ℂ))=W neg h B s := by
    cases neg <;> simp [Angular.kernelSign,W,endpoint,Complex.ofReal_cos]
  unfold Angular.noncollinearCoefficient Angular.coefficient
  simp_rw [he]
  rw [div_eq_mul_inv,mul_comm (exp _) _,mul_assoc,←integral_const_mul]
  apply congrArg (fun v : ℂ=>(((m+1).factorial:ℂ)*(2*(Real.pi:ℂ))^m)⁻¹*v)
  apply setIntegral_congr_fun (BoundaryJets.Tails.fundamentalCube_measurable m)
  intro x _
  exact original_particle_density m neg h B logB hy hB x

end
end LinIsing.UISDC.Noncollinear

/- UISDCNoncollinearPoleSet -/

/-! The boundary transfer-product pole locus for both noncollinear
orientations. The zero-total-momentum constraint excludes the negative
endpoint in every odd particle order. -/
namespace LinIsing.UISDC.Noncollinear
noncomputable section
open Set Complex Negative
open scoped BigOperators

theorem boundary_strict_root (neg : Bool) (b : ℝ) {B : ℂ} (hB : 0<endpoint neg*B.im)
    {q : ℝ} (hq : Real.cos q≠endpoint neg) : ‖rho neg b B q‖<1 := by
  apply (physical_upper_root (W:=W neg b B q) ?_).2.1
  have he : W neg b B q=(b:ℂ)+B*((endpoint neg-Real.cos q:ℝ):ℂ) := by simp only [W,ofReal_sub,ofReal_cos]
  simp only [he,Complex.add_im,Complex.mul_im,ofReal_im,ofReal_re,mul_zero,zero_add]
  cases neg with
  | false =>
    simp only [endpoint,Bool.false_eq_true,ite_false,one_mul] at hB hq ⊢
    exact mul_pos hB (sub_pos.mpr (lt_of_le_of_ne (Real.cos_le_one _) hq))
  | true =>
    simp only [endpoint,ite_true,neg_one_mul] at hB hq ⊢
    exact mul_pos_of_neg_of_neg (neg_pos.mp hB) (sub_neg.mpr (lt_of_le_of_ne (Real.neg_one_le_cos _) hq.symm))

theorem endpoint_character (neg : Bool) {q : ℝ} (hq : Real.cos q=endpoint neg) :
    exp ((q:ℂ)*I)=(endpoint neg:ℂ) := by
  have hc : (Real.cos q)^2=1 := by cases neg <;> simp_all [endpoint]
  have hs : Real.sin q=0 := by nlinarith [Real.sin_sq_add_cos_sq q]
  rw [Complex.exp_mul_I,←ofReal_cos,←ofReal_sin,hq,hs,ofReal_zero,zero_mul,add_zero]

theorem boundary_pole_forces_resonance {n : ℕ} (neg : Bool) {b : ℝ} (hb : b∈Ioo (-1:ℝ) 1)
    {B : ℂ} (hB : 0<endpoint neg*B.im) (q : Fin n→ℝ)
    (hz : (∏ i,rho neg b B (q i))=1) :
    (∀ i,Real.cos (q i)=endpoint neg) ∧ Collar.exceptional b n := by
  let u := fun i=>rho neg b B (q i)
  have hnorm (i) : ‖u i‖≤1 := (central_root hb neg hB (q i)).2.2
  have hall (i) : Real.cos (q i)=endpoint neg := by
    by_contra hh
    have hlt := boundary_strict_root neg b hB hh
    have he := Finset.prod_le_prod_of_subset_of_le_one₀ (f:=fun j=>‖u j‖)
      (Finset.subset_univ ({i}:Finset (Fin n))) (fun j _=>norm_nonneg _) (fun j _ _=>hnorm j)
    simp only [Finset.prod_singleton,←norm_prod] at he
    have hle : 1≤‖u i‖ := by simpa only [u,hz,norm_one] using he
    exact (not_lt_of_ge hle) hlt
  let φ := Real.arccos b
  have hφ : Real.cos φ=b := Real.cos_arccos hb.1.le hb.2.le
  have he (i) : rho neg b B (q i)=exp (-((φ:ℂ)*I)) := by
    have hw : W neg b B (q i)=(b:ℂ) := by rw [W,←Complex.ofReal_cos,hall,sub_self,mul_zero,add_zero]
    rw [rho,hw,←hφ,ISO.upperRoot_at_angle_exp (Real.arccos_pos.mpr hb.2) (Real.arccos_lt_pi.mpr hb.1)]
  simp only [he,Fin.prod_const,←Complex.exp_nat_mul] at hz
  have hpos : (n:ℂ)*(-((φ:ℂ)*I))= -((n:ℂ)*(φ:ℂ)*I) := by ring
  rw [hpos,exp_neg,inv_eq_one] at hz
  exact ⟨hall,hz⟩

theorem physical_finite_gap {n : ℕ} (neg : Bool) {b : ℝ} (hb : b∈Ioo (-1:ℝ) 1)
    {B : ℂ} (hB : 0<endpoint neg*B.im) (q : Fin n→ℝ) (hchar : (∏ i,exp ((q i:ℂ)*I))=1)
    (hgood : neg=true ∧ Odd n ∨ ¬Collar.exceptional b n) :
    1-(∏ i,rho neg b B (q i))≠0 := by
  intro h
  obtain ⟨hall,hex⟩ := boundary_pole_forces_resonance neg hb hB q (sub_eq_zero.mp h).symm
  rcases hgood with ⟨rfl,hodd⟩|hn
  · have he (i) := endpoint_character true (hall i)
    simp only [he,Fin.prod_const,endpoint,ite_true,ofReal_neg,ofReal_one,hodd.neg_one_pow] at hchar
    norm_num at hchar
  · exact hn hex

end
end LinIsing.UISDC.Noncollinear

/- UISDCCompactIntegralGerm -/

/-! At a fixed finite order, pointwise analyticity of the actual joint
kernel across the compact angular cube supplies a common energy disk
and a genuine holomorphic continuation of the angular integral. -/
noncomputable section
namespace LinIsing.UISDC.Noncollinear
open Set Metric Filter MeasureTheory
open scoped Topology

theorem weighted_compact_integral_analyticAt {n d : ℕ} {T : Set (Fin n→ℝ)} (hT : IsCompact T)
    (w : (Fin n→ℝ)→ℂ) (hw : Measurable w) (M : ℝ) (hM : 0≤M) (hbnd : ∀ x∈T,‖w x‖≤M)
    {J : (Fin n→ℝ)→(Fin d→ℂ)} (hJ : Continuous J) {b : ℂ} (G : ℂ×(Fin d→ℂ)→ℂ)
    (hG : ∀ x∈T,AnalyticAt ℂ G (b,J x)) :
    AnalyticAt ℂ (fun z=>∫ x in T,w x*G (z,J x)) b := by
  let O := {v : ℂ×(Fin n→ℝ) | AnalyticAt ℂ G (v.1,J v.2)}
  have ho : IsOpen O := (isOpen_analyticAt ℂ G).preimage (continuous_fst.prodMk (hJ.comp continuous_snd))
  have hsub : ({b}:Set ℂ)×ˢT⊆O := by
    rintro ⟨z,x⟩ ⟨hz,hx⟩
    obtain rfl := mem_singleton_iff.mp hz
    exact hG x hx
  obtain ⟨V,W,hV,_,hVb,hTW,hU⟩ := generalized_tube_lemma (isCompact_singleton (x:=b)) hT ho hsub
  have hv := hVb (mem_singleton b)
  have h := ISO.analytic_weighted_compact_graph hT hJ (B:=w) hw.aestronglyMeasurable
    hM ((ae_restrict_mem (μ:=volume) hT.measurableSet).mono hbnd) hV G
    (fun z hz x hx=>hU (show (z,x)∈V×ˢW from ⟨hz,hTW hx⟩)) b hv
  exact h

theorem compact_integral_analyticAt {n d : ℕ} {T : Set (Fin n→ℝ)} (hT : IsCompact T)
    {J : (Fin n→ℝ)→(Fin d→ℂ)} (hJ : Continuous J) {b : ℂ} (G : ℂ×(Fin d→ℂ)→ℂ)
    (hG : ∀ x∈T,AnalyticAt ℂ G (b,J x)) :
    AnalyticAt ℂ (fun z=>∫ x in T,G (z,J x)) b := by
  simpa only [one_mul] using weighted_compact_integral_analyticAt hT (fun _=>1) measurable_const 1
    zero_le_one (fun _ _=>by simp) hJ G hG

end LinIsing.UISDC.Noncollinear

end

/- UISDCNoncollinearFiniteGerm -/

/-! Compact nonresonant contours for the actual finite complete coefficient.
The negative odd configuration is excluded by its total angular character,
even at an exceptional scalar phase. -/
noncomputable section
namespace LinIsing.UISDC.Noncollinear
open Set Metric Filter MeasureTheory Complex Negative
open scoped Topology BigOperators

def realSection (m : ℕ) (x : Fin m→ℝ) : Fin (m+1)→ℂ := fun i=>(Angular.constrainedAngles 0 x i:ℂ)

theorem real_section_continuous (m : ℕ) : Continuous (realSection m) := by
  apply continuous_pi
  intro i
  induction i using Fin.lastCases with
  | last => simp only [realSection,Angular.constrainedAngles,Fin.lastCases_last];fun_prop
  | cast i => simp only [realSection,Angular.constrainedAngles,Fin.lastCases_castSucc];fun_prop

theorem section_character (m : ℕ) (x : Fin m→ℝ) : ∏ i,Complex.exp (realSection m x i*I)=1 := by
  rw [←Complex.exp_sum,←Finset.sum_mul]
  simp only [realSection,←Complex.ofReal_sum,Angular.constrainedAngles_total,Complex.ofReal_zero,zero_mul,Complex.exp_zero]

theorem retained_analytic {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] (l k : ℕ)
    {q : Fin (l+k)→X→ℂ} {x : X} (hq : ∀ i,AnalyticAt ℂ (q i) x) :
    AnalyticAt ℂ (fun y=>retainedZeros l k (fun i=>q i y)) x := by
  exact unordered_analytic (fun i j=>(Complex.analyticAt_sin.comp (((hq (i.castAdd k)).sub (hq (j.castAdd k))).div_const)).pow 2)

def finiteKernel (n : ℕ) (neg : Bool) (s : ℤ) (B : ℂ→ℂ) (v : ℂ×(Fin n→ℂ)) : ℂ :=
  let Z := ∏ i,rho neg v.1 (B v.1) (v.2 i)
  (1+Z)/(1-Z)*retainedZeros n 0 v.2*filledNumerator n 0 neg v.1 (B v.1) (chosenLog s (B v.1)) v.2

theorem finite_kernel_analytic_of_gap (m : ℕ) (neg : Bool) (s : ℤ) {B : ℂ→ℂ} {b : ℝ}
    (hb : b∈Ioo (-1:ℝ) 1) (hB : AnalyticAt ℂ B (b:ℂ)) (hmargin : 0<endpoint neg*(B b).im)
    (x : Fin m→ℝ) (hgap : 1-(∏ i,rho neg b (B b) (realSection m x i))≠0) :
    AnalyticAt ℂ (finiteKernel (m+1) neg s B) ((b:ℂ),realSection m x) := by
  let q := Angular.constrainedAngles 0 x
  let n := m+1
  let v : ℂ×(Fin n→ℂ) := ((b:ℂ),realSection m x)
  have hs : B b∈slitPlane := Or.inr (fun e=>by rw [e,mul_zero] at hmargin;exact lt_irrefl _ hmargin)
  have ht : AnalyticAt ℂ (fun w : ℂ×(Fin n→ℂ)=>w.1) v := analyticAt_fst
  have hB' := hB.comp (f:=fun w : ℂ×(Fin n→ℂ)=>w.1) (x:=v) analyticAt_fst
  have hl : AnalyticAt ℂ (fun w : ℂ×(Fin n→ℂ)=>chosenLog s (B w.1)) v := (hB'.clog hs).add analyticAt_const
  have hq (i : Fin n) : AnalyticAt ℂ (fun w : ℂ×(Fin n→ℂ)=>w.2 i) v :=
    ((ContinuousLinearMap.proj i : (Fin n→ℂ) →L[ℂ] ℂ).comp
      (ContinuousLinearMap.snd ℂ ℂ (Fin n→ℂ))).analyticAt _
  have hroot (i : Fin n) := central_root hb neg hmargin (q i)
  have ha (i : Fin n) := (hroot i).1
  have hd (i j : Fin n) : 1-rho neg b (B b) (q i)*rho neg b (B b) (q j)≠0 := by
    let δ := min (-(rho neg b (B b) (q i)).im) (-(rho neg b (B b) (q j)).im)
    have hδ : 0<δ := lt_min (neg_pos.mpr (hroot i).2.1) (neg_pos.mpr (hroot j).2.1)
    have di := min_le_left (-(rho neg b (B b) (q i)).im) (-(rho neg b (B b) (q j)).im)
    have dj := min_le_right (-(rho neg b (B b) (q i)).im) (-(rho neg b (B b) (q j)).im)
    exact norm_pos_iff.mp ((sq_pos_of_pos hδ).trans_le (reciprocal_lower_gap hδ (by dsimp [δ];linarith only [di]) (by dsimp [δ];linarith only [dj])))
  have hu (i : Fin n) : AnalyticAt ℂ (fun w : ℂ×(Fin n→ℂ)=>rho neg w.1 (B w.1) (w.2 i)) v :=
    (upperRoot_analytic_of_germ (ha i)).comp_of_eq (ht.add (hB'.mul (analyticAt_const.sub (Complex.analyticAt_cos.comp (hq i))))) rfl
  have hZ := Finset.analyticAt_fun_prod Finset.univ (fun i _=>hu i)
  exact ((((analyticAt_const.add hZ).div (analyticAt_const.sub hZ) hgap).mul (retained_analytic n 0 hq)).mul
    (filled_analytic n 0 neg ht hB' hl hq ha hd))

theorem finite_kernel_analytic (m : ℕ) (neg : Bool) (s : ℤ) {B : ℂ→ℂ} {b : ℝ}
    (hb : b∈Ioo (-1:ℝ) 1) (hB : AnalyticAt ℂ B (b:ℂ)) (hmargin : 0<endpoint neg*(B b).im)
    (good : neg=true ∧ Odd (m+1) ∨ ¬Collar.exceptional b (m+1)) (x : Fin m→ℝ) :
    AnalyticAt ℂ (finiteKernel (m+1) neg s B) ((b:ℂ),realSection m x) :=
  finite_kernel_analytic_of_gap m neg s hb hB hmargin x
    (physical_finite_gap neg hb hmargin (Angular.constrainedAngles 0 x) (section_character m x) good)

end LinIsing.UISDC.Noncollinear

end

/- UISDCNoncollinearHead -/

/-! The nonsingular lower-order coefficients on the physical noncollinear
collar. The analytic continuation is the integral of the filled physical
kernel on the original compact contour. -/
noncomputable section
namespace LinIsing.UISDC.Noncollinear
open Set Metric Filter MeasureTheory Complex Negative
open scoped BigOperators Topology

theorem angular_cube_ae (m : ℕ) :
    BoundaryJets.Tails.fundamentalCube m =ᵐ[volume] ISO.angularCube m := by
  have hbox : ISO.angularCube m=Icc (fun _ : Fin m=>(-Real.pi)) (fun _=>Real.pi) := by
    ext q
    simp only [ISO.angularCube,mem_univ_pi,mem_Icc,Pi.le_def]
    exact forall_and
  rw [hbox]
  exact Measure.univ_pi_Ioc_ae_eq_Icc (μ:=fun _ : Fin m=>(volume:Measure ℝ))

def extendedHead (m : ℕ) (neg : Bool) (s : ℤ) (B : ℂ→ℂ) (z : ℂ) : ℂ :=
  (((m+1).factorial:ℂ)*(2*(Real.pi:ℂ))^m)⁻¹*
      ∫ x in ISO.angularCube m,finiteKernel (m+1) neg s B (z,realSection m x)

theorem extended_head_analytic (m : ℕ) (neg : Bool) (s : ℤ) {B : ℂ→ℂ} {b : ℝ}
    (hb : b∈Ioo (-1:ℝ) 1) (hB : AnalyticAt ℂ B (b:ℂ))
    (hs : 0<endpoint neg*(B b).im)
    (good : neg=true ∧ Odd (m+1) ∨ ¬Collar.exceptional b (m+1)) :
    AnalyticAt ℂ (extendedHead m neg s B) (b:ℂ) := by
  apply AnalyticAt.mul analyticAt_const
  exact compact_integral_analyticAt (ISO.cube_compact m) (real_section_continuous m) _
    (fun x _=>finite_kernel_analytic m neg s hb hB hs good x)

theorem extended_head_physical (m : ℕ) (neg : Bool) (s : ℤ) (B : ℂ→ℂ) {z : ℂ}
    (hz : 0<z.im) (hB : 0<endpoint neg*(B z).im) :
    extendedHead m neg s B z=Angular.noncollinearCoefficient (m+1) z (B z) (chosenLog s (B z)) neg := by
  have hB' : B z≠0 := by intro h;rw [h,Complex.zero_im,mul_zero] at hB;exact lt_irrefl _ hB
  rw [true_noncollinear_integral m neg z (B z) (chosenLog s (B z)) hz hB]
  unfold extendedHead
  congr 1
  rw [setIntegral_congr_set (angular_cube_ae m)]
  apply setIntegral_congr_fun (ISO.cube_compact m).measurableSet
  intro x _
  let q := realSection m x
  have hu (i : Fin (m+1)) : ‖rho neg z (B z) (q i)‖<1 :=
    (physical_upper_root (upper_real_W (neg:=neg) hz hB (Angular.constrainedAngles 0 x i))).2.1
  have hden (i j : Fin (m+1)) : 1-rho neg z (B z) (q i)*rho neg z (B z) (q j)≠0 := by
    intro h
    have he : ‖rho neg z (B z) (q i)*rho neg z (B z) (q j)‖<1 := by
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_left (hu j).le (norm_nonneg _)).trans_lt (by simpa using hu i)
    rw [←sub_eq_zero.mp h,norm_one] at he
    exact lt_irrefl _ he
  have he (i : Fin (m+1)) : exp (-gamma neg z (B z) (q i))=rho neg z (B z) (q i) := exp_neg_arcoshLift _
  change (1+∏ i,rho neg z (B z) (q i))/(1-∏ i,rho neg z (B z) (q i))*
      retainedZeros (m+1) 0 q*filledNumerator (m+1) 0 neg z (B z) (chosenLog s (B z)) q =
    (1+∏ i,exp (-gamma neg z (B z) (q i)))/(1-∏ i,exp (-gamma neg z (B z) (q i)))*
      numerator neg z (B z) (chosenLog s (B z)) q
  simp_rw [he]
  rw [numerator_factorization (m+1) 0 neg z (B z) _ (exp_chosenLog _ hB') q hden,mul_assoc]

theorem physical_finite_head_germ (m : ℕ) (neg : Bool) (s : ℤ) {B : ℂ→ℂ} {b : ℝ}
    (hb : b∈Ioo (-1:ℝ) 1) (hB : AnalyticAt ℂ B (b:ℂ)) (hs : 0<endpoint neg*(B b).im)
    (good : neg=true ∧ Odd (m+1) ∨ ¬Collar.exceptional b (m+1)) :
    Collar.upperLocalHolomorphic
      (fun z=>Angular.noncollinearCoefficient (m+1) z (B z) (chosenLog s (B z)) neg) b := by
  let g := extendedHead m neg s B
  have hg : AnalyticAt ℂ g (b:ℂ) := extended_head_analytic m neg s hb hB hs good
  have hm : ∀ᶠ z in 𝓝 (b:ℂ),0<endpoint neg*(B z).im :=
    (continuousAt_const.mul (Complex.continuous_im.continuousAt.comp hB.continuousAt)).eventually
      (Ioi_mem_nhds hs)
  obtain ⟨r,hr,hrb⟩ := Metric.mem_nhds_iff.mp hm
  let U := {z : ℂ | AnalyticAt ℂ g z}∩ball (b:ℂ) r
  refine ⟨U,(isOpen_analyticAt ℂ g).inter isOpen_ball,⟨hg,mem_ball_self hr⟩,
    g,fun z hz=>hz.1.differentiableAt.differentiableWithinAt,?_⟩
  intro z hz
  exact extended_head_physical m neg s B hz.2 (hrb hz.1.2)

theorem admissible_head_germ {d : ℕ} {F : Collar.Family d} (hF : Collar.Admissible F)
    {b : ℝ} (hb : b∈Icc F.a F.b) {η : Fin d→ℂ} (hη : η∈Collar.parameterSet F) {N : ℕ}
    (hN : 0<N) (good : F.negativeEndpoint=true ∧ Odd N ∨ ¬Collar.exceptional b N) :
    Collar.upperLocalHolomorphic (fun z=>Collar.coeff F N z η) b := by
  obtain ⟨ha,_,hb',_,⟨V,hV,hsub,hchart,_⟩,β,hβ,hmargin⟩ := hF
  let e := fun z : ℂ=>(z,η)
  have he : Continuous e := continuous_id.prodMk continuous_const
  let U := e⁻¹'V
  have hU : IsOpen U := hV.preimage he
  have hv : (b:ℂ)∈U := hsub ⟨⟨b,hb,rfl⟩,subset_closure hη⟩
  have hhol : DifferentiableOn ℂ (fun z : ℂ=>F.chart z η) U := by
    intro z hz
    exact ((hchart.differentiableAt (hV.mem_nhds hz)).comp z
      (differentiableAt_id.prodMk (differentiableAt_const η))).differentiableWithinAt
  have hs := hβ.trans_le (hmargin b hb η hη)
  cases N with
  | zero => omega
  | succ m =>
    exact physical_finite_head_germ m F.negativeEndpoint F.logSheet
      ⟨ha.trans_le hb.1,hb.2.trans_lt hb'⟩ (hhol.analyticOnNhd hU (b:ℂ) hv) hs good

end LinIsing.UISDC.Noncollinear

end

/- UISDCNoncollinearTransferInput -/

/-! The actual A.3 source family of the noncollinear manuscript, with a
single radius and all constants uniform in the closed auxiliary set. -/
noncomputable section
namespace LinIsing.UISDC.Noncollinear
open Set Metric Filter Complex Negative MeasureTheory BoundaryJets.Tails
open scoped BigOperators Topology

set_option maxHeartbeats 1200000 in
theorem actual_transfer_source {d : ℕ} (F : Collar.Family d) (hF : Collar.Admissible F) :
    ∃ y>0,y≤1 ∧ ∃ c>0,∃ κ>0,∃ M≥0,∀ m : ℕ,∃ C>0,
      ∀ η∈closure (Collar.parameterSet F),∀ keep : ℕ→Bool,
      ∃ src : Transfer.SourceData m (F.a-y) (F.b+y) y,
        src.factors=(fun r=>physicalFactors F η m r keep) ∧ src.q₀=baseAngle F.negativeEndpoint ∧ src.total=0 ∧
        src.κ=κ ∧ src.c=c ∧ src.M=M ∧ src.C=C ∧
        (∀ z∈Transfer.closedRectangle (F.a-y) (F.b+y) y,closedBall z y⊆src.neighborhood) ∧
        (∀ z∈src.neighborhood,F.chart z η∈slitPlane ∧ 0<endpoint F.negativeEndpoint*(F.chart z η).im) := by
  obtain ⟨U,hU,hbase,β,hβ,M,hM,κ,hκ,hchart,hgamma,hden,hamp⟩ := physical_transfer_family F hF
  obtain ⟨y,hy,hy1,hlen⟩ := common_thermal_rectangle hF hU hbase
  obtain ⟨c,hc,hdamp⟩ := signed_inward_damping F.negativeEndpoint hβ
  refine ⟨y,hy,hy1,c,hc,κ,hκ,M,hM,?_⟩
  intro m
  obtain ⟨C,hC,hbound⟩ := hamp (m+1)
  refine ⟨C,hC,?_⟩
  intro η hη keep
  let V := (fun z : ℂ=>(z,η))⁻¹'U
  have hrect : Transfer.closedRectangle (F.a-y) (F.b+y) y⊆V :=
    fun z hz=>hlen η hη z hz z (mem_closedBall_self hy.le)
  have hol (z) (hz : z∈V) := scalar_chart_analytic F hU (fun p hp=>(hchart p hp).1) hz
  let src : Transfer.SourceData m (F.a-y) (F.b+y) y := {
    q₀ := baseAngle F.negativeEndpoint
    total := 0
    factors := fun r=>physicalFactors F η m r keep
    neighborhood := V
    neighborhood_open := hU.preimage (continuous_id.prodMk continuous_const)
    contains_rectangle := hrect
    c := c
    C := C
    κ := κ
    M := M
    c_pos := hc
    C_pos := hC
    κ_pos := hκ
    M_nonneg := hM
    amplitude_analytic := by
      intro r x _ z hz
      by_cases use : keep (m+r+1)=true
      · simp only [physicalFactors,ite_eq_left use]
        exact scalar_filled_analytic (m+1) r F.negativeEndpoint F.logSheet (hol z hz)
          (hchart _ hz).2.1 (fun a=>(hgamma _ hz a).1) (hden _ hz) _
      · simp only [physicalFactors,ite_eq_right use]
        exact analyticAt_const
    gamma_analytic := by
      intro r i x _ z hz
      let q := Transfer.inputAngles (m+r) (baseAngle F.negativeEndpoint) (Transfer.sourceTheta (m+r+1) 0 (baseAngle F.negativeEndpoint)) x i
      exact ((hgamma _ hz q).1).comp_of_eq (analyticAt_id.add ((hol z hz).mul analyticAt_const)) rfl
    amplitude_measurable := by
      intro r z hz
      by_cases use : keep (m+r+1)=true
      · simp only [physicalFactors,ite_eq_left use]
        have hcont := real_filled_continuous z (F.chart z η) (chosenLog F.logSheet (F.chart z η))
          (m+1) r F.negativeEndpoint (fun a=>(hgamma _ hz a).1) (hden _ hz)
        let Q := Transfer.inputAngles (m+r) (baseAngle F.negativeEndpoint)
          (Transfer.sourceTheta (m+r+1) 0 (baseAngle F.negativeEndpoint))
        let P := fun x : Fin (m+r)→ℝ => fun i : Fin ((m+1)+r) => Q x (retainedIndex m r i)
        have hP : Measurable P := measurable_pi_iff.mpr (fun i =>
          (measurable_pi_apply (retainedIndex m r i)).comp (angles_measurable (m+r)
            (baseAngle F.negativeEndpoint) (Transfer.sourceTheta (m+r+1) 0 (baseAngle F.negativeEndpoint))))
        exact (hcont.measurable.comp hP).aestronglyMeasurable
      · simp only [physicalFactors,ite_eq_right use]
        exact aestronglyMeasurable_const
    gamma_measurable := by
      intro r i z hz
      exact ((real_gamma_continuous F.negativeEndpoint z (F.chart z η)
        (fun a=>(hgamma _ hz a).1)).measurable.comp
          ((measurable_pi_apply i).comp (angles_measurable _ _ _))).aestronglyMeasurable
    amplitude_bound := by
      intro r x _ z hz
      by_cases use : keep (m+r+1)=true
      · simp only [physicalFactors,ite_eq_left use]
        apply (hbound r (z,η) hz _).trans_eq
        rw [show m+1+r=m+r+1 by omega]
      · simp only [physicalFactors,ite_eq_right use,norm_zero]
        positivity
    gamma_derivative := by
      intro r i x _ z hz
      exact (hgamma _ hz _).2
    open_attenuation := by
      intro r i x hx z hz
      have hc' : z∈Transfer.closedRectangle (F.a-y) (F.b+y) y :=
        ⟨⟨hz.1.1.le,hz.1.2.le⟩,⟨hz.2.1.le,hz.2.2.le⟩⟩
      exact hdamp z (F.chart z η) hz.2.1 (hz.2.2.le.trans hy1) (hchart _ (hrect hc')).2.2
        _ (bounded_displacement hx _ i) }
  exact ⟨src,rfl,rfl,rfl,rfl,rfl,rfl,rfl,fun z hz w hw=>hlen η hη z hz w hw,
    fun z hz=>⟨(hchart _ hz).2.1,hβ.trans_le (hchart _ hz).2.2⟩⟩

end LinIsing.UISDC.Noncollinear

end

/- UISDCPhysicalPowers -/

/-! In the open physical half-collar the complete kernel is the bilateral
geometric sum. The coefficient of every power is an actual Haar integral
both before and after the zero/pi change to shortest displacements. -/
noncomputable section
namespace LinIsing.UISDC.Noncollinear
open Set Filter MeasureTheory Complex Negative BoundaryJets.Tails
open scoped Topology BigOperators

def physicalZ {N : ℕ} (neg : Bool) (z B : ℂ) (q : Fin N→ℝ) :=
  ∏ i,exp (-gamma neg z B (q i))

def physicalPower (m : ℕ) (neg : Bool) (z B logB : ℂ) (L : ℕ) : ℂ :=
  (((m+1).factorial:ℂ)*(2*(Real.pi:ℂ))^m)⁻¹*∫ x in fundamentalCube m,
    physicalZ neg z B (Angular.constrainedAngles 0 x)^L*
      numerator neg z B logB (fun i=>(Angular.constrainedAngles 0 x i:ℂ))

theorem continuous_physical_Z {m : ℕ} {neg : Bool} {z B : ℂ} (hz : 0<z.im) (hB : 0<endpoint neg*B.im) :
    Continuous (physicalZ (N:=m) neg z B) := by
  apply continuous_finsetProd
  intro i _
  exact Complex.continuous_exp.comp ((real_gamma_continuous neg z B (fun x=>(physical_upper_root
    (upper_real_W hz hB x)).2.2.2)).comp (continuous_apply i)).neg

theorem norm_physical_Z_lt_one {m : ℕ} {neg : Bool} {z B : ℂ} (hz : 0<z.im) (hB : 0<endpoint neg*B.im)
    (q : Fin (m+1)→ℝ) : ‖physicalZ neg z B q‖<1 := by
  let a := fun i=>exp (-gamma neg z B (q i))
  have hroot (i) : ‖a i‖<1 := by
    rw [show a i=rho neg z B (q i) from exp_neg_arcoshLift _]
    exact (physical_upper_root (upper_real_W hz hB (q i))).2.1
  change ‖∏ i,a i‖<1
  rw [norm_prod,Fin.prod_univ_castSucc]
  have hm := Finset.prod_le_one₀ (s:=Finset.univ (α:=Fin m))
    (fun i _=>norm_nonneg (a i.castSucc)) (fun i _=>(hroot i.castSucc).le)
  exact (mul_le_mul_of_nonneg_right hm (norm_nonneg _)).trans_lt (by simpa using hroot (Fin.last m))

theorem physical_Z_regular {m : ℕ} {neg : Bool} {z B : ℂ}
    (hg : ∀ x : ℝ,AnalyticAt ℂ arcoshLift (W neg z B x)) :
    Continuous (physicalZ (N:=m) neg z B) := by
  apply continuous_finsetProd
  intro i _
  exact Complex.continuous_exp.comp ((real_gamma_continuous neg z B hg).comp (continuous_apply i)).neg

theorem physical_numerator_regular (m : ℕ) {neg : Bool} {z B logB : ℂ}
    (hg : ∀ x : ℝ,AnalyticAt ℂ arcoshLift (W neg z B x))
    (hd : ∀ x y : ℝ,1-rho neg z B x*rho neg z B y≠0) (hl : exp logB=B) :
    Continuous (fun q : Fin m→ℝ=>numerator neg z B logB (fun i=>(q i:ℂ))) := by
  have he (q : Fin m→ℝ) := numerator_factorization m 0 neg z B logB hl (fun i=>(q i:ℂ)) (fun i j=>hd _ _)
  have hfun : (fun q : Fin m→ℝ=>numerator neg z B logB (fun i=>(q i:ℂ)))=
      fun q=>retainedZeros m 0 (fun i=>(q i:ℂ))*filledNumerator m 0 neg z B logB (fun i=>(q i:ℂ)) :=
    funext he
  rw [hfun]
  apply Continuous.mul
  · apply continuous_iff_continuousAt.mpr
    intro q
    let p := fun x : Fin m→ℝ=>fun i=>(x i:ℂ)
    have A : AnalyticAt ℂ (retainedZeros m 0) (p q) := retained_analytic m 0 (fun i=>(ContinuousLinearMap.proj (R:=ℂ) (φ:=fun _ : Fin m=>ℂ) i).analyticAt _)
    exact A.continuousAt.comp (continuous_pi (fun i=>Complex.continuous_ofReal.comp (continuous_apply i))).continuousAt
  · exact real_filled_continuous z B logB m 0 neg hg hd

theorem strictly_inside_pair_gap {neg : Bool} {z B : ℂ} (hz : 0<z.im) (hB : 0<endpoint neg*B.im)
    (x y : ℝ) : 1-rho neg z B x*rho neg z B y≠0 := by
  have hm (q : ℝ) : ‖rho neg z B q‖<1 := (physical_upper_root (upper_real_W hz hB q)).2.1
  intro e
  have h : ‖rho neg z B x*rho neg z B y‖<1 := by
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left (hm y).le (norm_nonneg _)).trans_lt (by simpa using hm x)
  rw [←sub_eq_zero.mp e,norm_one] at h
  exact lt_irrefl _ h

theorem continuous_physical_numerator (m : ℕ) {neg : Bool} {z B logB : ℂ}
    (hz : 0<z.im) (hB : 0<endpoint neg*B.im) (hl : exp logB=B) :
    Continuous (fun q : Fin m→ℝ=>numerator neg z B logB (fun i=>(q i:ℂ))) :=
  physical_numerator_regular m (fun x=>(physical_upper_root (upper_real_W hz hB x)).2.2.2)
    (strictly_inside_pair_gap hz hB) hl

theorem power_sum_physical (m : ℕ) {neg : Bool} {z B logB : ℂ} (hz : 0<z.im)
    (hB : 0<endpoint neg*B.im) (hl : exp logB=B) :
    HasSum (fun a : ℤ=>physicalPower m neg z B logB a.natAbs)
      (Angular.noncollinearCoefficient (m+1) z B logB neg) := by
  let q := Angular.constrainedAngles (d:=m) 0
  let Z := fun x=>physicalZ neg z B (q x)
  let H := fun x=>numerator neg z B logB (fun i=>(q x i:ℂ))
  have hqc : Continuous q := by
    apply continuous_pi
    intro i
    refine Fin.lastCases ?_ (fun j=>?_) i
    · simp only [q,Angular.constrainedAngles,Fin.lastCases_last];fun_prop
    · simp only [q,Angular.constrainedAngles,Fin.lastCases_castSucc];fun_prop
  have hh := ISO.geometric_integral_compact (m:=m) Z H ((continuous_physical_Z hz hB).comp hqc)
    ((continuous_physical_numerator (m+1) hz hB hl).comp hqc) (fun x _=>norm_physical_Z_lt_one hz hB (q x))
  rw [true_noncollinear_integral m neg z B logB hz hB]
  unfold physicalPower
  simp_rw [setIntegral_congr_set (angular_cube_ae m)]
  exact hh.mul_left _

theorem displacement_power_regular (m L : ℕ) {neg : Bool} {z B logB : ℂ} (hg : ∀ x : ℝ,AnalyticAt ℂ arcoshLift (W neg z B x))
    (hd : ∀ x y : ℝ,1-rho neg z B x*rho neg z B y≠0) (hl : exp logB=B) :
    physicalPower m neg z B logB L=
      (((m+1).factorial:ℂ)*(2*(Real.pi:ℂ))^m)⁻¹*∫ x in fundamentalCube m,
        physicalZ neg z B (sourceAngles neg m x)^L*
          numerator neg z B logB (fun i=>(sourceAngles neg m x i:ℂ)) := by
  unfold physicalPower
  congr 1
  let f := fun q : Fin (m+1)→ℝ=>physicalZ neg z B q^L*numerator neg z B logB (fun i=>(q i:ℂ))
  apply measured_zero_momentum neg m (P:=f)
  · exact (((physical_Z_regular hg).pow L).mul (physical_numerator_regular (m+1) hg hd hl)).measurable
  · intro q
    simp only [f,physicalZ,short_gamma,short_numerator]

theorem displacement_power (m L : ℕ) {neg : Bool} {z B logB : ℂ} (hz : 0<z.im)
    (hB : 0<endpoint neg*B.im) (hl : exp logB=B) :
    physicalPower m neg z B logB L=
      (((m+1).factorial:ℂ)*(2*(Real.pi:ℂ))^m)⁻¹*∫ x in fundamentalCube m,
        physicalZ neg z B (sourceAngles neg m x)^L*
          numerator neg z B logB (fun i=>(sourceAngles neg m x i:ℂ)) :=
  displacement_power_regular m L (fun x=>(physical_upper_root (upper_real_W hz hB x)).2.2.2)
    (strictly_inside_pair_gap hz hB) hl

end LinIsing.UISDC.Noncollinear

end

/- UISDCNoncollinearPowerIdentification -/

/-! Actual retained transfer powers in the open half-collar, with the
two independent normalizations, the full fixed-momentum measure, and
the common zero or pi displacement, including the dependent angle. -/
namespace LinIsing.UISDC.Noncollinear
noncomputable section
open Set MeasureTheory Complex Negative BoundaryJets.Tails
open scoped BigOperators

theorem numerator_cast {a b : ℕ} (h : a=b) (neg : Bool) (z B L : ℂ) (q : Fin b→ℂ) :
    numerator neg z B L (fun i=>q (finCongr h i))=numerator neg z B L q := by
  subst b
  rfl

theorem retention_real_angles (m r : ℕ) (q : Fin (m+r+1)→ℝ) :
    retainedZeros (m+1) r (fun i=>(q (retainedIndex m r i):ℂ))=
      (retainedSines (fun i : Fin (m+1)=>q (Fin.castLE (by omega) i)):ℝ) := by
  have hi (i : Fin (m+1)) :
      retainedIndex m r (i.castAdd r)=Fin.castLE (by omega : m+1≤m+r+1) i :=
    Fin.ext rfl
  rw [retainedZeros,←InteriorSite.pair_order,original_pair_order,retainedSines]
  simp [hi]

set_option maxHeartbeats 1200000 in
theorem power_identity_on_regular_sheet {d : ℕ} (F : Collar.Family d) (η : Fin d→ℂ)
    (m r L : ℕ) (keep : ℕ→Bool) {z : ℂ}
    (hs : F.chart z η∈slitPlane)
    (hg : ∀ x : ℝ,AnalyticAt ℂ arcoshLift (W F.negativeEndpoint z (F.chart z η) x))
    (hd : ∀ x y : ℝ,1-rho F.negativeEndpoint z (F.chart z η) x*rho F.negativeEndpoint z (F.chart z η) y≠0) :
    Transfer.actualPower (physicalFactors F η m r keep) (m+1) (by omega)
        (baseAngle F.negativeEndpoint) (Transfer.sourceTheta (m+r+1) 0 (baseAngle F.negativeEndpoint)) L z =
      if keep (m+r+1) then physicalPower (m+r) F.negativeEndpoint z (F.chart z η)
        (chosenLog F.logSheet (F.chart z η)) L else 0 := by
  let neg := F.negativeEndpoint
  let B := F.chart z η
  let logB := chosenLog F.logSheet B
  have hl : exp logB=B := exp_chosenLog _ (slitPlane_ne_zero hs)
  let q₀ := baseAngle neg
  let θ := Transfer.sourceTheta (m+r+1) 0 q₀
  by_cases use : keep (m+r+1)=true
  · simp only [ite_eq_left use]
    rw [displacement_power_regular _ _ hg hd hl]
    unfold Transfer.actualPower
    have hn :
        (((m+r+1).factorial:ℂ)*(2*(Real.pi:ℂ))^(m+r))⁻¹=
        (((m+r+1).factorial:ℂ))⁻¹*(((2*Real.pi:ℝ):ℂ))⁻¹^(m+r) := by
      rw [mul_inv,←inv_pow];push_cast;rfl
    rw [hn]
    congr 1
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro x
    let q := sourceAngles neg (m+r) x
    let q' := fun i : Fin (m+1+r)=>(q (retainedIndex m r i):ℂ)
    have hgap (i j : Fin (m+1+r)) : 1-rho neg z B (q' i)*rho neg z B (q' j)≠0 :=
      hd _ _
    let qC:=fun i : Fin (m+r+1)=>(q i:ℂ)
    have eqN : numerator neg z B logB q'=numerator neg z B logB qC :=
      numerator_cast (a:=m+1+r) (b:=m+r+1) (by omega) neg z B logB qC
    have eqV := congrArg (fun t : ℂ=>t*filledNumerator (m+1) r neg z B logB q')
      (retention_real_angles m r q)
    have hfac := eqN.symm.trans ((numerator_factorization (m+1) r neg z B logB hl q' hgap).trans eqV)
    change (if keep (m+r+1) then filledNumerator (m+1) r neg z B logB q' else 0)*
      physicalZ neg z B q^L*(transferSineWeight (m+r) (m+1) (by omega) θ x:ℂ)=
      physicalZ neg z B q^L*numerator neg z B logB qC
    rw [Transfer.sine_weight_physical (m+r) (m+1) (by omega) q₀ θ x,ite_eq_left use,hfac]
    change filledNumerator (m+1) r neg z B logB q'*physicalZ neg z B q^L*
      (retainedSines (fun i : Fin (m+1)=>q (Fin.castLE (by omega) i)):ℂ)=
      physicalZ neg z B q^L*(_*filledNumerator (m+1) r neg z B logB q')
    ring
  · simp [use,Transfer.actualPower,physicalFactors]

theorem actual_power_is_physical {d : ℕ} (F : Collar.Family d) (η : Fin d→ℂ)
    (m r L : ℕ) (keep : ℕ→Bool) {z : ℂ} (hz : 0<z.im)
    (hs : F.chart z η∈slitPlane) (hB : 0<endpoint F.negativeEndpoint*(F.chart z η).im) :
    Transfer.actualPower (physicalFactors F η m r keep) (m+1) (by omega)
        (baseAngle F.negativeEndpoint) (Transfer.sourceTheta (m+r+1) 0 (baseAngle F.negativeEndpoint)) L z =
      if keep (m+r+1) then physicalPower (m+r) F.negativeEndpoint z (F.chart z η)
        (chosenLog F.logSheet (F.chart z η)) L else 0 :=
  power_identity_on_regular_sheet F η m r L keep hs
    (fun x=>(physical_upper_root (upper_real_W hz hB x)).2.2.2) (strictly_inside_pair_gap hz hB)

theorem matching_particle {d m : ℕ} {a b y : ℝ} (F : Collar.Family d)
    (η : Fin d→ℂ) (keep : ℕ→Bool) (src : Transfer.SourceData m a b y)
    (hf : src.factors=fun r=>physicalFactors F η m r keep)
    (hq : src.q₀=baseAngle F.negativeEndpoint) (ht : src.total=0) {z : ℂ}
    (hz : 0<z.im) (hs : F.chart z η∈slitPlane)
    (hB : 0<endpoint F.negativeEndpoint*(F.chart z η).im) (r L : ℕ) :
    src.particle r L z=if keep (m+r+1) then physicalPower (m+r) F.negativeEndpoint z
      (F.chart z η) (chosenLog F.logSheet (F.chart z η)) L else 0 := by
  unfold Transfer.SourceData.particle
  rw [hf,hq,ht]
  exact actual_power_is_physical F η m r L keep hz hs hB

end
end LinIsing.UISDC.Noncollinear

/- UISDCNoncollinearPowerBudget -/

/-! The quantitative noncollinear transfer estimate before summing powers.
A single disk radius and one derivative constant work for the entire
closed auxiliary family, both orientations, every parity mask, every
positive power L and all N. The winding distance is retained. -/
namespace LinIsing.UISDC.Noncollinear
noncomputable section
open Set Filter Metric Complex Negative BoundaryJets.Tails
open scoped Topology BigOperators

def chartPower {d : ℕ} (F : Collar.Family d) (η : Fin d→ℂ) (m r L : ℕ) (keep : ℕ→Bool) : ℂ→ℂ :=
  Transfer.actualPower (physicalFactors F η m r keep) (m+1) (by omega)
    (baseAngle F.negativeEndpoint) (Transfer.sourceTheta (m+r+1) 0 (baseAngle F.negativeEndpoint)) L

theorem physical_power_budget {d : ℕ} (F : Collar.Family d) (hF : Collar.Admissible F) :
    ∃ y>0,y≤1 ∧ ∃ c>0,∃ κ>0,∀ m : ℕ,1≤m → ∀ j : ℕ,∃ D>0,
      ∀ η∈closure (Collar.parameterSet F),∀ keep : ℕ→Bool,∀ r L : ℕ,1≤L →
      ∀ z∈Transfer.closedRectangle (F.a-y) (F.b+y) y,
        AnalyticAt ℂ (chartPower F η m r L keep) z ∧
        ‖iteratedDeriv j (chartPower F η m r L keep) z‖≤
          D^(m+r+1)/((m+r+1).factorial:ℝ)*Real.exp (-κ*((m+r+1:ℕ):ℝ)^2)*
          (L:ℝ)^((j:ℝ)-transferExponent (m+r) (m+1))*
          Real.exp (-(c/2)*L*(((m+r+1:ℕ):ℝ)*z.im+
            (Winding.windingDistance (-((m+r+1:ℕ):ℝ)*baseAngle F.negativeEndpoint))^2/((m+r+1:ℕ):ℝ))) ∧
        (0<z.im → chartPower F η m r L keep z =
          if keep (m+r+1) then physicalPower (m+r) F.negativeEndpoint z (F.chart z η)
            (chosenLog F.logSheet (F.chart z η)) L else 0) := by
  obtain ⟨y,hy,hy₁,c,hc,κ,hκ,M,hM,all⟩ := actual_transfer_source F hF
  refine ⟨y,hy,hy₁,c,hc,κ,hκ,?_⟩
  intro m hm j
  obtain ⟨C,hC,source⟩ := all m
  obtain ⟨D,hD,est⟩ := Transfer.transfer_power_derivative_estimate (m+1) j hC hM hy hc
  refine ⟨D,hD,?_⟩
  intro η hη keep r L hL z hz
  obtain ⟨src,hfactor,hq,ht,hκ',hc',hM',hC',hdisk,hbranch⟩ := source η hη keep
  let θ := Transfer.sourceTheta (m+r+1) src.total src.q₀
  have incl : closedBall z y⊆src.neighborhood := hdisk z hz
  have hab : F.a-y<F.b+y := by linarith only [hF.2.1,hy]
  have hInput : Transfer.DiskHypotheses (src.factors r) src.q₀ θ z y c
      (C^(m+r+1)*Real.exp (-κ*((m+r+1:ℕ):ℝ)^2)) M := by
    rw [←hc',←hM',←hC',←hκ']
    exact {
      amplitude_analytic := fun x hx w hw=>src.amplitude_analytic r x hx w (incl hw)
      gamma_analytic := fun i x hx w hw=>src.gamma_analytic r i x hx w (incl hw)
      amplitude_measurable := fun w hw=>src.amplitude_measurable r w (incl hw)
      gamma_measurable := fun i w hw=>src.gamma_measurable r i w (incl hw)
      amplitude_bound := fun x hx w hw=>src.amplitude_bound r x hx w (incl hw)
      first_derivative := fun i x hx w hw=>src.gamma_derivative r i x hx w (incl hw)
      attenuation := fun i _ hx=>src.boundary_attenuation hab hy r i hx hz }
  have result := est κ (d:=m+r) (by omega) (src.factors r) src.q₀ θ z
    (Winding.centeredAngle_le _) hz.2.1 hInput (by omega) L hL
  have he : Transfer.actualPower (src.factors r) (m+1) (by omega) src.q₀ θ L=
      chartPower F η m r L keep := by simp only [θ,chartPower,hfactor,hq,ht]
  rw [he] at result
  have hbound := result.2
  simp only [θ,Transfer.sourceTheta,Transfer.windingDistance_centered,ht,zero_sub,hq,neg_mul] at hbound ⊢
  refine ⟨result.1,hbound,?_⟩
  intro hpos
  obtain ⟨hs,hsign⟩ := hbranch z (incl (mem_closedBall_self hy.le))
  exact actual_power_is_physical F η m r L keep hpos hs hsign

theorem bilateral_sum_fold {f : ℕ→ℂ} {s : ℂ} (hs : HasSum (fun a : ℤ=>f a.natAbs) s) :
    Summable (fun l : ℕ=>f (l+1)) ∧ s=f 0+2*∑' l : ℕ,f (l+1) := by
  have hpos : Summable f := by
    simpa only [Function.comp_def,Int.natAbs_natCast] using
      hs.summable.comp_injective (show Function.Injective (fun i : ℕ=>(i:ℤ)) from Nat.cast_injective)
  have htail := (summable_nat_add_iff 1).mpr hpos
  have h₁ : HasSum (fun n : ℕ=>f ((n:ℤ).natAbs)) (∑' n : ℕ,f n) := by simpa using hpos.hasSum
  have h₂ : HasSum (fun n : ℕ=>f (-(n+1:ℤ)).natAbs) (∑' n : ℕ,f (n+1)) := by
    simpa only [Int.natAbs_neg,←Nat.cast_succ,Int.natAbs_natCast] using htail.hasSum
  have eq := hs.unique (HasSum.of_nat_of_neg_add_one h₁ h₂)
  rw [hpos.tsum_eq_zero_add] at eq
  exact ⟨htail,eq.trans (by ring)⟩

theorem complete_power_identity (m : ℕ) {neg : Bool} {z B logB : ℂ} (hz : 0<z.im)
    (hB : 0<endpoint neg*B.im) (hl : exp logB=B) :
    Summable (fun l : ℕ=>physicalPower m neg z B logB (l+1)) ∧
    Angular.noncollinearCoefficient (m+1) z B logB neg =
      physicalPower m neg z B logB 0+2*∑' l : ℕ,physicalPower m neg z B logB (l+1) :=
  bilateral_sum_fold (power_sum_physical m hz hB hl)

end
end LinIsing.UISDC.Noncollinear

/- UISDCNoncollinearFirstOrder -/

/-! The first physical pole on each selected prime line and the analytic
continuation of all lower particle coefficients of that same parity. -/
noncomputable section
namespace LinIsing.UISDC.Noncollinear
open Set Filter Complex Negative
open scoped Topology

theorem prime_angle_range {p r : ℕ} (hp : 0<p) (hr : 0<r) (hrp : 2*r<p) :
    0<2*Real.pi*r/p ∧ 2*Real.pi*r/p<Real.pi := by
  have hpr : 0<(p:ℝ) := by exact_mod_cast hp
  have hrr : 0<(r:ℝ) := by exact_mod_cast hr
  have hlen : 2*(r:ℝ)<p := by exact_mod_cast hrp
  exact ⟨div_pos (mul_pos (by positivity) hrr) hpr,(div_lt_iff₀ hpr).mpr (by
    linarith only [mul_lt_mul_of_pos_left hlen Real.pi_pos])⟩

theorem prime_phase_resonance {p r : ℕ} (hp : p.Prime) (hr : 0<r) (hrp : 2*r<p) (N : ℕ) :
    Collar.exceptional (Real.cos (2*Real.pi*r/p)) N ↔ p∣N := by
  have hrg := prime_angle_range hp.pos hr hrp
  have hcop : r.Coprime p := (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hr (by omega))).symm
  let f := 2*Real.pi*r/p
  have hphase : ((f:ℝ):ℂ)*I=2*(Real.pi:ℂ)*I*((r:ℂ)/(p:ℂ)) := by dsimp only [f];push_cast;ring
  unfold Collar.exceptional
  rw [Real.arccos_cos hrg.1.le hrg.2.le]
  have hprim := Complex.isPrimitiveRoot_exp_of_coprime r p hp.ne_zero hcop
  change exp ((N:ℂ)*(f:ℂ)*I)=1 ↔ _
  rw [mul_assoc,hphase,Complex.exp_nat_mul]
  exact hprim.pow_eq_one_iff_dvd N

theorem first_parity_order {p : ℕ} (hp : p.Prime) (hop : Odd p) (odd : Bool) {j : ℕ}
    (hj : 0<j) (hjn : j<(if odd then p else 2*p)) (hpar : j%2=(if odd then p else 2*p)%2) :
    ¬p∣j := by
  cases odd with
  | true => exact Nat.not_dvd_of_pos_of_lt hj hjn
  | false =>
    rintro ⟨k,rfl⟩
    have hk : k<2 := (Nat.mul_lt_mul_left hp.pos).mp (by simpa [Nat.mul_comm 2 p] using hjn)
    have hpos : k≠0 := by rintro rfl;simp at hj
    have he : k=1 := by omega
    rw [he,Nat.mul_one] at hpar
    have h := Nat.odd_iff.mp hop
    simp at hpar
    omega

theorem selected_lower_coefficients {d : ℕ} {F : Collar.Family d} (hF : Collar.Admissible F)
    {p r : ℕ} (hp : p.Prime) (hop : Odd p) (hr : 0<r) (hrp : 2*r<p) (odd : Bool)
    (hb : Real.cos (2*Real.pi*r/p)∈Icc F.a F.b) {η : Fin d→ℂ} (hη : η∈Collar.parameterSet F)
    {j : ℕ} (hj : 0<j) (hjn : j<(if odd then p else 2*p)) (hpar : j%2=(if odd then p else 2*p)%2) :
    Collar.upperLocalHolomorphic (fun h=>Collar.coeff F j h η) (Real.cos (2*Real.pi*r/p)) :=
  admissible_head_germ hF hb hη hj (Or.inr (fun e=>
    first_parity_order hp hop odd hj hjn hpar ((prime_phase_resonance hp hr hrp j).mp e)))

end LinIsing.UISDC.Noncollinear

end

/- UISDCNoncollinearLeading -/

/-! The phase and all factors of the noncollinear manuscript amplitude.
Odd orders retain their prescribed physical logarithm, whereas the even
order uses the principal upper-half-plane root of the oriented B. -/
noncomputable section
namespace LinIsing.UISDC.Noncollinear
open Set Filter Complex Negative Targets
open scoped Topology BigOperators

theorem leading_period_ne_zero {d : ℕ} (F : Collar.Family d) (η : Fin d→ℂ) {n : ℕ} (hn : 0<n)
    {φ : ℝ} (hφ : 0<φ) (hπ : φ<Real.pi) : leadingPeriod F η n φ≠0 := by
  let a := Negative.alpha n
  let k := ⌊a⌋₊
  have hv : 0<(k:ℝ)+1-a := sub_pos.mpr (Nat.lt_floor_add_one a)
  have hG : (Real.Gamma ((k:ℝ)+1-a):ℂ)≠0 := ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos hv).ne'
  have hP : (Negative.factorialProduct n:ℂ)≠0 := ofReal_ne_zero.mpr ((Finset.prod_pos (fun i _=>div_pos (by positivity : 0<(i.factorial:ℝ)) (pow_pos (by norm_num : 0<(2:ℝ)) i))) : 0<Negative.factorialProduct n).ne'
  have hn' : 0<(n:ℝ) := by exact_mod_cast hn
  have hn0 : (((n:ℝ)^(a-3/2):ℝ):ℂ)≠0 := ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hn' _).ne'
  have h₂ : (((2:ℝ)^(1-a):ℝ):ℂ)≠0 := ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (by norm_num) _).ne'
  have hden₁ : ((Real.pi^(((n:ℝ)-1)/2):ℝ):ℂ)≠0 :=
    ofReal_ne_zero.mpr (Real.rpow_pos_of_pos Real.pi_pos _).ne'
  have hden₂ : (((Real.sin φ)^(2*a):ℝ):ℂ)≠0 :=
    ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi hφ hπ) _).ne'
  let B := F.chart (Real.cos φ:ℂ) η
  let e := if F.negativeEndpoint then -B else B
  have hroot : (if Odd n then exp (chosenLog F.logSheet B/2) else exp (Complex.log e/2))≠0 := by
    split_ifs <;> exact Complex.exp_ne_zero _
  unfold leadingPeriod
  exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (mul_ne_zero (mul_ne_zero h₂ (zpow_ne_zero _ I_ne_zero)) (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)))
      hroot) hP) hn0) hG) (mul_ne_zero hden₁ hden₂)

end LinIsing.UISDC.Noncollinear

end

