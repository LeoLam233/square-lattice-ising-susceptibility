import IsingCommon.UISDCNoncollinearAnalytic
import IsingCommon.UISDCFrechetJets

/-! A single open neighborhood of the actual chart on the entire larger
closed parameter polydisk and angular torus. All physical determinations
of the logarithm use the prescribed sheet. -/
namespace LinIsing.UISDC.Noncollinear
noncomputable section
open Set Metric Filter Complex Cluster
open scoped Topology BigOperators

def familyBase {d : ℕ} (F : Collar.Family d) : Set (ParameterPoint d) :=
  Collar.realInterval F.a F.b ×ˢ closure (Collar.parameterSet F)

def realAngles : Set ℂ := Complex.ofReal '' Icc (-Real.pi) Real.pi

theorem compact_family_base {d : ℕ} {F : Collar.Family d} (hF : Collar.Admissible F) :
    IsCompact (familyBase F) := by
  have hc : IsCompact (closure (Collar.parameterSet F)) := by
    rw [Collar.parameterSet,closure_pi_set]
    simpa only [closure_ball _ (hF.2.2.2.1 _).ne'] using
      (isCompact_univ_pi (fun i=>isCompact_closedBall (F.center i) (F.polyradius i)))
  exact (isCompact_Icc.image Complex.continuous_ofReal).prod hc

theorem family_branch_region {d : ℕ} {F : Collar.Family d} (hF : Collar.Admissible F) :
    ∃ V : Set (ParameterPoint d),∃ Z : Set ℂ,IsOpen V ∧ IsOpen Z ∧ familyBase F⊆V ∧ realAngles⊆Z ∧
      (∀ p∈V,DifferentiableAt ℂ (fun x : ParameterPoint d=>F.chart x.1 x.2) p ∧ F.chart p.1 p.2∈slitPlane) ∧
      ∃ κ>0,∀ l : ℕ,∃ C>0,∀ k : ℕ,∀ p∈V,∀ q : Fin (l+k)→ℂ,(∀ i,q i∈Z) →
        let B := F.chart p.1 p.2
        let logB := Negative.chosenLog F.logSheet B
        (∀ i,AnalyticAt ℂ Negative.arcoshLift (W F.negativeEndpoint p.1 B (q i))) ∧
        (∀ i j,1-rho F.negativeEndpoint p.1 B (q i)*rho F.negativeEndpoint p.1 B (q j)≠0) ∧
        numerator F.negativeEndpoint p.1 B logB q=retainedZeros l k q*filledNumerator l k F.negativeEndpoint p.1 B logB q ∧
        ‖filledNumerator l k F.negativeEndpoint p.1 B logB q‖≤C^(l+k)*Real.exp (-κ*((l+k:ℕ):ℝ)^2) := by
  have hd := hF
  obtain ⟨ha,_,hb,_,⟨U,hU,hsub,hc,M,hM⟩,β,hβ,hm⟩ := hd
  let f := fun x : ParameterPoint d=>F.chart x.1 x.2
  have hf (x) (hx : x∈U) : DifferentiableAt ℂ f x := hc.differentiableAt (hU.mem_nhds hx)
  let neg := F.negativeEndpoint
  let S := base neg F.a F.b β M
  obtain ⟨r₁,hr₁,κ,hκ,hW⟩ := uniform_filled_block (M:=M) neg ha hb hβ
  obtain ⟨r₂,hr₂,c,hc',A,_,hR⟩ := compact_root_neighborhood (M:=M) neg ha hb hβ
  let r := min r₁ r₂
  have hr : 0<r := lt_min hr₁ hr₂
  let G := fun p : ParameterPoint d × ℂ => (p.1.1,f p.1,p.2)
  let O := {p : ParameterPoint d × ℂ | p.1∈U ∧ f p.1∈slitPlane ∧ G p∈thickening r S}
  have ho : IsOpen O := by
    apply isOpen_iff_mem_nhds.mpr
    intro p hp
    have hc₁ := (hf p.1 hp.1).continuousAt.comp (continuous_fst.continuousAt (x:=p))
    have hg : ContinuousAt G p := (continuous_fst.comp continuous_fst).continuousAt.prodMk (hc₁.prodMk continuous_snd.continuousAt)
    exact (continuous_fst.continuousAt.eventually (hU.mem_nhds hp.1)).and
      ((hc₁.eventually (Complex.isOpen_slitPlane.mem_nhds hp.2.1)).and (hg.eventually (isOpen_thickening.mem_nhds hp.2.2)))
  have incl : familyBase F ×ˢ realAngles ⊆ O := by
    rintro ⟨⟨z,η⟩,q⟩ ⟨⟨⟨b,hb₀,rfl⟩,hη⟩,hq⟩
    let p : ParameterPoint d := ((b:ℂ),η)
    have hp : p∈familyBase F := ⟨⟨b,hb₀,rfl⟩,hη⟩
    have hβ' : β≤endpoint neg*(f p).im := by
      have : NeBot (𝓝[Collar.parameterSet F] η) := mem_closure_iff_nhdsWithin_neBot.mp hη
      have hcont : ContinuousAt (fun e : Fin d→ℂ=>endpoint neg*(F.chart (b:ℂ) e).im) η :=
        continuousAt_const.mul (Complex.continuous_im.continuousAt.comp ((hf p (hsub hp)).continuousAt.comp (continuous_const.prodMk continuous_id).continuousAt))
      exact le_of_tendsto_of_tendsto tendsto_const_nhds (hcont.tendsto.mono_left nhdsWithin_le_nhds)
        (by filter_upwards [self_mem_nhdsWithin (a:=η) (s:=Collar.parameterSet F)] with e he
            exact hm b hb₀ e he)
    have hsl : f p∈slitPlane := Or.inr (fun e=>by rw [e,mul_zero] at hβ';exact (not_le_of_gt hβ) hβ')
    exact ⟨hsub hp,hsl,self_subset_thickening hr _ ⟨hp.1,⟨by simpa [mem_closedBall,dist_zero_right] using hM p (hsub hp),hβ'⟩,hq⟩⟩
  obtain ⟨V,Z,hV,hZ,hs,hz,hout⟩ := generalized_tube_lemma (compact_family_base hF)
    (isCompact_Icc.image Complex.continuous_ofReal : IsCompact realAngles) ho incl
  have hq0 : (0:ℂ)∈Z := hz ⟨0,⟨neg_nonpos.mpr Real.pi_pos.le,Real.pi_pos.le⟩,ofReal_zero⟩
  have hx {p : ParameterPoint d} (hp : p∈V) := hout (show (p,(0:ℂ))∈V×ˢZ from ⟨hp,hq0⟩)
  refine ⟨V,Z,hV,hZ,hs,hz,fun p hp=>⟨hf p (hx hp).1,(hx hp).2.1⟩,κ,hκ,?_⟩
  intro l
  obtain ⟨C,hC,hbnd⟩ := hW l
  refine ⟨C,hC,?_⟩
  intro k p hp q hq
  let B := f p
  have hmem (i) : (p.1,B,q i)∈cthickening r S :=
    thickening_subset_cthickening _ _ (hout (show (p,q i)∈V×ˢZ from ⟨hp,hq i⟩)).2.2
  have hb₀ (i) := hR (p.1,B,q i) (cthickening_mono (min_le_right _ _) S (hmem i))
  have he := hbnd k p.1 B (Negative.chosenLog F.logSheet B) (Negative.exp_chosenLog _ (slitPlane_ne_zero (hx hp).2.1))
    (hM p (hx hp).1) q (fun i=>cthickening_mono (min_le_left _ _) S (hmem i))
  exact ⟨fun i=>(hb₀ i).1,fun i j=>norm_pos_iff.mp ((sq_pos_of_pos hc').trans_le (Negative.reciprocal_lower_gap hc' (hb₀ i).2.1 (hb₀ j).2.1)),he⟩

end
end LinIsing.UISDC.Noncollinear

/-! The retained collision block (1250–1278) with the actual jointly
holomorphic physical quotient and the Cauchy bounds for every fixed
thermal derivative and every auxiliary coordinate multi-index. -/
namespace LinIsing.UISDC.Noncollinear
noncomputable section
open Set Metric Filter Complex Negative
open scoped Topology BigOperators

def actualFilled {d : ℕ} (F : Collar.Family d) (l k : ℕ)
    (x : ParameterPoint d × (Fin (l+k)→ℂ)) : ℂ :=
  let B := F.chart x.1.1 x.1.2
  filledNumerator l k F.negativeEndpoint x.1.1 B (Negative.chosenLog F.logSheet B) x.2

theorem chart_filled_analytic {d : ℕ} {F : Collar.Family d} (l k : ℕ) (p : ParameterPoint d)
    (q : Fin (l+k)→ℂ) (hb : AnalyticAt ℂ (fun x : ParameterPoint d=>F.chart x.1 x.2) p)
    (hs : F.chart p.1 p.2∈slitPlane)
    (hg : ∀ i,AnalyticAt ℂ arcoshLift (W F.negativeEndpoint p.1 (F.chart p.1 p.2) (q i)))
    (hd : ∀ i j,1-rho F.negativeEndpoint p.1 (F.chart p.1 p.2) (q i)*rho F.negativeEndpoint p.1 (F.chart p.1 p.2) (q j)≠0) :
    AnalyticAt ℂ (actualFilled F l k) (p,q) := by
  let X := ParameterPoint d × (Fin (l+k)→ℂ)
  have hh : AnalyticAt ℂ (fun x : X=>x.1.1) (p,q) := analyticAt_fst.comp analyticAt_fst
  have hB : AnalyticAt ℂ (fun x : X=>F.chart x.1.1 x.1.2) (p,q) :=
    hb.comp (f:=fun x : X=>x.1) (x:=(p,q)) analyticAt_fst
  have hl : AnalyticAt ℂ (fun x : X=>Negative.chosenLog F.logSheet (F.chart x.1.1 x.1.2)) (p,q) :=
    (hB.clog hs).add analyticAt_const
  have hq (i : Fin (l+k)) : AnalyticAt ℂ (fun x : X=>x.2 i) (p,q) :=
    ((ContinuousLinearMap.proj i : (Fin (l+k)→ℂ) →L[ℂ] ℂ).comp
      (ContinuousLinearMap.snd ℂ (ParameterPoint d) (Fin (l+k)→ℂ))).analyticAt _
  exact filled_analytic l k F.negativeEndpoint hh hB hl hq hg hd

theorem chart_filled_differentiable {d : ℕ} {F : Collar.Family d} (l k : ℕ) (p : ParameterPoint d)
    (q : Fin (l+k)→ℂ) (hb : DifferentiableAt ℂ (fun x : ParameterPoint d=>F.chart x.1 x.2) p)
    (hs : F.chart p.1 p.2∈slitPlane)
    (hg : ∀ i,AnalyticAt ℂ arcoshLift (W F.negativeEndpoint p.1 (F.chart p.1 p.2) (q i)))
    (hd : ∀ i j,1-rho F.negativeEndpoint p.1 (F.chart p.1 p.2) (q i)*rho F.negativeEndpoint p.1 (F.chart p.1 p.2) (q j)≠0) :
    DifferentiableAt ℂ (actualFilled F l k) (p,q) := by
  let X := ParameterPoint d × (Fin (l+k)→ℂ)
  let Y := (ℂ × ℂ × ℂ) × (Fin (l+k)→ℂ)
  let raw := fun t : Y=>filledNumerator l k F.negativeEndpoint t.1.1 t.1.2.1 t.1.2.2 t.2
  let c := fun t : X=>F.chart t.1.1 t.1.2
  let lift := fun t : X=>((t.1.1,c t,Negative.chosenLog F.logSheet (c t)),t.2)
  have h₁ : AnalyticAt ℂ (fun x : Y=>x.1.1) (lift (p,q)) := analyticAt_fst.comp analyticAt_fst
  have h₂ : AnalyticAt ℂ (fun x : Y=>x.1.2.1) (lift (p,q)) := analyticAt_fst.comp (analyticAt_snd.comp analyticAt_fst)
  have h₃ : AnalyticAt ℂ (fun x : Y=>x.1.2.2) (lift (p,q)) := analyticAt_snd.comp (analyticAt_snd.comp analyticAt_fst)
  have hq (i : Fin (l+k)) : AnalyticAt ℂ (fun x : Y=>x.2 i) (lift (p,q)) :=
    ((ContinuousLinearMap.proj i : (Fin (l+k)→ℂ) →L[ℂ] ℂ).comp
      (ContinuousLinearMap.snd ℂ (ℂ × ℂ × ℂ) (Fin (l+k)→ℂ))).analyticAt _
  have hraw : AnalyticAt ℂ raw (lift (p,q)) := filled_analytic l k F.negativeEndpoint h₁ h₂ h₃ hq hg hd
  have hc : DifferentiableAt ℂ c (p,q) := hb.comp (f:=fun x : X=>x.1) (p,q) differentiableAt_fst
  have hl : DifferentiableAt ℂ (fun x : X=>Negative.chosenLog F.logSheet (c x)) (p,q) :=
    (hc.clog hs).add (differentiableAt_const _)
  have hL : DifferentiableAt ℂ lift (p,q) :=
    ((differentiableAt_fst.comp _ differentiableAt_fst).prodMk (hc.prodMk hl)).prodMk differentiableAt_snd
  exact hraw.differentiableAt.comp (f:=lift) (p,q) hL

theorem exponential_linear_cost {C : ℝ} (hC : 0<C) :
    ∃ L>0,∀ n : ℕ,C^n≤Real.exp (L*(n:ℝ)*Real.log (n+1)) := by
  let L := (|Real.log C|+1)/Real.log 2
  have h₂ : 0<Real.log 2 := Real.log_pos (by norm_num)
  have hL : 0<L := div_pos (by positivity) h₂
  refine ⟨L,hL,?_⟩
  intro n
  cases n with
  | zero => simp
  | succ n =>
    let N := n+1
    have hN : (1:ℝ)≤(N:ℝ) := by exact_mod_cast Nat.succ_pos n
    have hlog : Real.log 2≤Real.log ((N:ℝ)+1) := Real.log_le_log (by norm_num) (by linarith)
    have hleft : Real.log C≤L*Real.log ((N:ℝ)+1) := calc
      _≤|Real.log C|+1 := by linarith only [le_abs_self (Real.log C)]
      _=L*Real.log 2 := by dsimp only [L];field_simp [ne_of_gt h₂]
      _≤_ := mul_le_mul_of_nonneg_left hlog hL.le
    have he : C^N=Real.exp ((N:ℝ)*Real.log C) := by rw [Real.exp_nat_mul,Real.exp_log hC]
    change C^N≤Real.exp (L*(N:ℝ)*Real.log ((N:ℝ)+1))
    rw [he]
    exact Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_left hleft (Nat.cast_nonneg N)])

theorem manuscript_retained_block {d : ℕ} (F : Collar.Family d) (hF : Collar.Admissible F) :
    ∃ V : Set (ParameterPoint d),∃ Z : Set ℂ,IsOpen V ∧ IsOpen Z ∧ familyBase F⊆V ∧ realAngles⊆Z ∧
    ∃ κ>0,∀ l : ℕ,∃ L>0,
      (∀ k : ℕ,∀ p∈V,∀ q : Fin (l+k)→ℂ,(∀ i,q i∈Z) →
        DifferentiableAt ℂ (actualFilled F l k) (p,q) ∧
          numerator F.negativeEndpoint p.1 (F.chart p.1 p.2) (Negative.chosenLog F.logSheet (F.chart p.1 p.2)) q =
            retainedZeros l k q*actualFilled F l k (p,q)) ∧
      ∀ j : ℕ,∀ I : List (Fin d),∃ D>0,∀ k : ℕ,∀ p∈V,∀ q : Fin (l+k)→ℂ,(∀ i,q i∈Z) →
        ‖Collar.mixedDerivative I j (fun h η=>actualFilled F l k ((h,η),q)) p.1 p.2‖≤
          D*Real.exp (-κ*((l+k:ℕ):ℝ)^2+L*((l+k:ℕ):ℝ)*Real.log (((l+k:ℕ):ℝ)+1)) := by
  obtain ⟨U,Z,hU,hZ,hbase,hz,hchart,κ,hκ,hall⟩ := family_branch_region hF
  let K := familyBase F
  obtain ⟨r,hr,hrU⟩ := (compact_family_base hF).exists_cthickening_subset_open hU hbase
  let t := r/2
  let V := thickening t K
  have ht : 0<t := half_pos hr
  have hsm : V⊆cthickening t K := thickening_subset_cthickening _ _
  have hball {p : ParameterPoint d} (hp : p∈V) : closedBall p t⊆U := by
    apply (closedBall_subset_cthickening (hsm hp) t).trans
    have hh := cthickening_cthickening_subset ht.le ht.le K
    rw [show t+t=r by dsimp only [t];ring] at hh
    exact hh.trans hrU
  have hsub {p : ParameterPoint d} (hp : p∈V) : p∈U := hball hp (mem_closedBall_self ht.le)
  refine ⟨V,Z,isOpen_thickening,hZ,self_subset_thickening ht _,hz,κ,hκ,?_⟩
  intro l
  obtain ⟨C,hC,hc⟩ := hall l
  obtain ⟨L,hL,hpow⟩ := exponential_linear_cost hC
  refine ⟨L,hL,?_,?_⟩
  · intro k p hp q hq
    have h := hc k p (hsub hp) q hq
    exact ⟨chart_filled_differentiable l k p q (hchart p (hsub hp)).1 (hchart p (hsub hp)).2 h.1 h.2.1,h.2.2.1⟩
  · intro j I
    let D := cauchyCost (mixedDirections j I).length t
    have hD : 0<D := cauchyCost_pos _ ht
    refine ⟨D,hD,?_⟩
    intro k p hp q hq
    let N := l+k
    let f := fun w : ParameterPoint d=>actualFilled F l k (w,q)
    have hf : DifferentiableOn ℂ f U := by
      intro w hw
      have e := hc k w hw q hq
      have ha := chart_filled_differentiable l k w q (hchart w hw).1 (hchart w hw).2 e.1 e.2.1
      have hι : DifferentiableAt ℂ (fun v : ParameterPoint d=>(v,q)) w :=
        differentiableAt_id.prodMk (differentiableAt_const q)
      exact (ha.comp (f:=fun v : ParameterPoint d=>(v,q)) w hι).differentiableWithinAt
    have hb (w) (hw : w∈closedBall p t) := (hc k w (hball hp hw) q hq).2.2.2
    have est := mixed_cauchy_holomorphic hU hf I j ht (hball hp) hb
    apply est.trans
    apply mul_le_mul_of_nonneg_left _ hD.le
    change C^N*Real.exp (-κ*(N:ℝ)^2)≤Real.exp (-κ*(N:ℝ)^2+L*(N:ℝ)*Real.log ((N:ℝ)+1))
    rw [Real.exp_add,mul_comm]
    exact mul_le_mul_of_nonneg_left (hpow N) (Real.exp_pos _).le

end
end LinIsing.UISDC.Noncollinear
