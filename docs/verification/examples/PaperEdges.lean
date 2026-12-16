import IsingCommon.UISDCManuscriptSlices
import IsingCommon.UISDCMixedSeries

/-! The labels of the regular edges in the long manuscript (lines 778–782).
The directed coupling is the original (Kx,Ky) or its exact axis exchange. -/
namespace LinIsing.UISDC.FaceSigns
noncomputable section
open Set Filter Lines Targets RegularFace
open scoped Topology Real

variable {K : Coupling} {e a : ℝ}

theorem high_sign (hK : K∈closure domainH) (hu : (w K).re≠0)
    (he : |e|=1) (ha : |a|≤1) (hrep : represents K a e) :
    e=(if 0<(w K).re then 1 else -1) := by
  have hy : |(z K).im|≤π/2 :=
    closure_minimal (t:={K : Coupling | |(z K).im| ≤ π/2}) (fun _ h => h.1.le)
      (isClosed_le (by unfold z;fun_prop) continuous_const) hK
  have hp := Real.cos_nonneg_of_mem_Icc (abs_le.mp hy)
  have hq := (signed_axis he).mp ⟨a,abs_le.mp ha,hrep⟩
  rw [hq] at hp
  have hc := Real.cosh_pos (z K).re
  have hs : e=1 ∨ e= -1 := by rcases abs_choice e with h|h <;> [left;right] <;> linarith
  split_ifs with h
  · rcases hs with h'|h'
    · exact h'
    · have ht : 0<Real.tanh (w K).re := by simpa using Profiles.tanh_strictMono h
      rw [h',neg_one_mul] at hp
      exact False.elim ((mul_neg_of_neg_of_pos (neg_lt_zero.mpr hc) ht).not_ge hp)
  · rcases hs with h'|h'
    · have ht : Real.tanh (w K).re<0 := by simpa using Profiles.tanh_strictMono (lt_of_le_of_ne (not_lt.mp h) hu)
      rw [h',one_mul] at hp
      exact False.elim ((mul_neg_of_pos_of_neg hc ht).not_ge hp)
    · exact h'

theorem low_sign (hK : K∈closure domainL) (hu : (w K).re≠0)
    (he : |e|=1) (ha : |a|≤1) (hrep : represents K a e) :
    Real.cos (z K).im≠0 ∧ e=(if 0<Real.cos (z K).im then 1 else -1) := by
  have hy : 0≤(w K).re :=
    closure_minimal (t:={K : Coupling | 0≤(w K).re}) (fun _ h => h.2.1.le)
      (isClosed_le continuous_const (by unfold w;fun_prop)) hK
  have ht : 0<Real.tanh (w K).re := by simpa using Profiles.tanh_strictMono (lt_of_le_of_ne hy hu.symm)
  have hc := mul_pos (Real.cosh_pos (z K).re) ht
  rw [(signed_axis he).mp ⟨a,abs_le.mp ha,hrep⟩,mul_assoc]
  rcases abs_choice e with h|h
  · have h' : e=1 := by linarith
    rw [h',one_mul,ite_eq_left hc]
    exact ⟨hc.ne',rfl⟩
  · have h' : e= -1 := by linarith
    rw [h',neg_one_mul,ite_eq_right (not_lt_of_ge (neg_nonpos.mpr hc.le))]
    exact ⟨(neg_lt_zero.mpr hc).ne,rfl⟩

theorem oriented_high {r : ℝ} (hr : 0<r) (sw : Bool) {t : ℂ}
    (ht : t∈frontier (sliceRegion .high r)) (ht' : t.re≠0)
    (he : |e|=1) (ha : |a|≤1) (hrep : represents (orientedLine r sw t) a e) :
    e=(if 0<t.re then 1 else -1) := by
  have hsl : Continuous (slice r) := by unfold slice;fun_prop
  have hK : slice r t∈frontier (phaseDomain .high) :=
    hsl.frontier_preimage_subset _ ((Profiles.exact_pullbacks hr .high).symm ▸ ht)
  have hJ : orientedLine r sw t∈frontier domainH :=
    (orient_frontier sw .high (slice r t)).mpr hK
  have hd : 0<secondScale r sw := by cases sw <;> simp [secondScale,hr]
  have hw : (w (orientedLine r sw t)).re=secondScale r sw*t.re := by
    rw [(oriented_axes r sw t).2,Complex.re_ofReal_mul]
  have hu : (w (orientedLine r sw t)).re≠0 := by rw [hw];exact mul_ne_zero hd.ne' ht'
  simp only [high_sign (frontier_subset_closure hJ) hu he ha hrep,hw,mul_pos_iff_of_pos_left hd]

end
end LinIsing.UISDC.FaceSigns


/-! The analytic chart (h,λ) and its actual inverse temperature and ratio B.
The radius here uses the max product norm, i.e. an open polydisk. -/
namespace LinIsing.UISDC.FaceSigns
noncomputable section
open Set Filter Metric Lines Targets RegularFace
open scoped Topology Real
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

def doubledSlice (u : Coupling) : Coupling := (u.1,u.2*u.1)
def jointLine (sw : Bool) (u : Coupling) : Coupling := orient sw (halveMap (doubledSlice u))
def jointEdge (sw : Bool) (e : ℝ) (u : Coupling) : Coupling :=
  ((edgeChart e (jointLine sw u)).1,u.2)

theorem doubled_determinant (u : Coupling) :
    let L := fderiv ℂ doubledSlice u
    (L (1,0)).1*(L (0,1)).2-(L (0,1)).1*(L (1,0)).2=u.1 := by
  have hf := hasFDerivAt_fst (𝕜:=ℂ) (p:=u)
  have hg := hasFDerivAt_snd (𝕜:=ℂ) (p:=u)
  have h := hf.prodMk (hg.mul hf)
  dsimp only
  unfold doubledSlice
  rw [show fderiv ℂ (fun u : Coupling => (u.1,u.2*u.1)) u=_ from h.fderiv]
  simp

theorem jointLine_analytic (sw : Bool) (u : Coupling) :
    AnalyticAt ℂ (jointLine sw) u := by
  have h : AnalyticAt ℂ doubledSlice u := analyticAt_fst.prod (analyticAt_snd.mul analyticAt_fst)
  have hd : AnalyticAt ℂ (fun u => halveMap (doubledSlice u)) u :=
    (halve_analytic _).comp h
  cases sw
  · exact hd
  · exact (analyticAt_snd.comp hd).prod (analyticAt_fst.comp hd)

theorem triangular_inverse {f : Coupling→Coupling} {u : Coupling}
    (hf : AnalyticAt ℂ f u) (hs : ∀ v, (f v).2=v.2)
    (ht : deriv (fun t => (f (t,u.2)).1) u.1 ≠ 0) :
    ∃ g : OpenPartialHomeomorph Coupling Coupling, u∈g.source ∧
      (g : Coupling→Coupling)=f ∧ AnalyticAt ℂ g.symm (f u) := by
  let D:=fderiv ℂ f u
  have hD : HasFDerivAt f D u := hf.hasStrictFDerivAt.hasFDerivAt
  have hd2 : ∀ v, (D v).2=v.2 := by
    have h := hD.snd
    have e : (fun v => (f v).2)=Prod.snd := funext hs
    rw [e] at h
    have he:=h.unique hasFDerivAt_snd
    intro v
    exact DFunLike.congr_fun he v
  have hd1 : (D (1,0)).1≠0 := by
    have hp : HasDerivAt (fun t : ℂ=>(t,u.2)) (1,0) u.1 :=
      (hasDerivAt_id _).prodMk (hasDerivAt_const _ _)
    have h := (hD.fst.comp_hasDerivAt u.1 hp).deriv
    exact (show deriv (fun t => (f (t,u.2)).1) u.1=(D (1,0)).1 from h) ▸ ht
  have hinj : Function.Injective D := by
    apply (injective_iff_map_eq_zero D).mpr
    intro v hv
    have he : v.2=0 := (hd2 v).symm.trans (congrArg Prod.snd hv)
    have hx : v=v.1 • ((1:ℂ),(0:ℂ)) := by ext1 <;> simp [he]
    have H : v.1*(D (1,0)).1=0 := by
      calc
        _ = (D (v.1 • ((1:ℂ),(0:ℂ)))).1 := by rw [map_smul];rfl
        _ = (D v).1 := by rw [←hx]
        _ = 0 := congrArg Prod.fst hv
    rw [hx,(mul_eq_zero.mp H).resolve_right hd1,zero_smul]
  have hsurj : Function.Surjective D :=
    (LinearMap.injective_iff_surjective (f:=D.toLinearMap)).mp hinj
  let d : Coupling ≃L[ℂ] Coupling := ContinuousLinearEquiv.ofBijective D
    (LinearMap.ker_eq_bot.mpr hinj) (LinearMap.range_eq_top.mpr hsurj)
  have hd : HasStrictFDerivAt f (d : Coupling →L[ℂ] Coupling) u := hf.hasStrictFDerivAt
  let g := hd.toOpenPartialHomeomorph f
  have hg : (g : Coupling → Coupling)=f := hd.toOpenPartialHomeomorph_coe
  have hu : u∈g.source := hd.mem_toOpenPartialHomeomorph_source
  refine ⟨g,hu,hg,?_⟩
  have ha : AnalyticAt ℂ g u := by rw [hg];exact hf
  rcases ha with ⟨ps,hps⟩
  have hp1 : ps 1=(continuousMultilinearCurryFin1 ℂ Coupling Coupling).symm
      (d : Coupling →L[ℂ] Coupling) := by
    apply (continuousMultilinearCurryFin1 ℂ Coupling Coupling).injective
    rw [LinearIsometryEquiv.apply_symm_apply]
    have hd' : HasFDerivAt (g : Coupling → Coupling) (d : Coupling →L[ℂ] Coupling) u := by
      rw [hg]; exact hd.hasFDerivAt
    exact hps.hasFDerivAt.unique hd'
  simpa only [hg] using (g.hasFPowerSeriesAt_symm hu hps hp1).analyticAt

end
end LinIsing.UISDC.FaceSigns

namespace LinIsing.UISDC.FaceSigns
noncomputable section
open Set Filter Metric Lines Targets RegularFace
open scoped Topology Real
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

theorem physical_inverse {r : ℝ} (hr : 0<r) (sw : Bool) {t : ℂ} {e a : ℝ}
    (hS : S (orientedLine r sw t)≠0) (hp : p (orientedLine r sw t)^2≠1)
    (he : |e|=1) (ha : |a|<1) (hrep : represents (orientedLine r sw t) a e) :
    t≠0 ∧ ∃ g : OpenPartialHomeomorph Coupling Coupling,
      (t,(r:ℂ))∈g.source ∧ (g : Coupling→Coupling)=jointEdge sw e ∧
      g (t,(r:ℂ))=((a:ℂ),(r:ℂ)) ∧ AnalyticAt ℂ g.symm ((a:ℂ),(r:ℂ)) := by
  have ht : t≠0 := by
    rintro rfl
    simp [S,(oriented_axes r sw 0).1] at hS
  let u : Coupling := (t,r)
  obtain ⟨h0,_,_,h1⟩ := physical_line_strict hr sw hS he ha hrep
  obtain ⟨g,_,hg,hA,_⟩ := physical_edge_chart e hS hp
  rw [hg] at hA
  change AnalyticAt ℂ (edgeChart e) (jointLine sw u) at hA
  have hF : AnalyticAt ℂ (jointEdge sw e) u :=
    (analyticAt_fst.comp (hA.comp (jointLine_analytic sw u))).prod analyticAt_snd
  have hval : jointEdge sw e u=((a:ℂ),(r:ℂ)) := Prod.ext h0 rfl
  obtain ⟨G,hG,hG',hinv⟩ := triangular_inverse hF (fun _=>rfl) h1
  exact ⟨ht,G,hG,hG',(congrFun hG' u).trans hval,hval ▸ hinv⟩

theorem cauchy_bounds {f : Coupling → ℂ} {Q : Coupling} {R M : ℝ} (hR : 0<R)
    (hf : ∀ x∈ball Q (2*R), AnalyticAt ℂ f x ∧ ‖f x‖≤M)
    (v : Coupling) (hv : v∈ball Q R) (i j : ℕ) :
    ‖mixedDerivative i j f v‖ ≤ ((i.factorial:ℝ)/R^i)*(((j.factorial:ℝ)/R^j)*M) := by
  have h : closedBall v R ⊆ ball Q (2*R) := by
    intro w hw
    exact mem_ball.mpr ((dist_triangle w v Q).trans_lt (by linarith [mem_closedBall.mp hw,mem_ball.mp hv]))
  exact InteriorSite.mixed_disk_estimate isOpen_ball
    (fun u hu => (hf u hu).1.differentiableAt.differentiableWithinAt) hR h
    (fun u hu => (hf u (h hu)).2) i j

theorem smaller_polydisk {r : ℝ} (hr : 0<r) (hr' : r≠1) (sw : Bool) {t : ℂ} {e a : ℝ}
    (hS : S (orientedLine r sw t)≠0) (hp : p (orientedLine r sw t)^2≠1)
    (he : |e|=1) (ha : |a|<1) (hrep : represents (orientedLine r sw t) a e)
    (hB : (Frontier.ratioB (orientedLine r sw t)).im≠0) :
    let u : Coupling := (t,r)
    let q : Coupling := (a,r)
    let B₀ := Frontier.ratioB (orientedLine r sw t)
    t≠0 ∧ ∃ G : OpenPartialHomeomorph Coupling Coupling, ∃ B : Coupling→ℂ, ∃ R M : ℝ,
      0<R ∧ 0<M ∧ (G : Coupling→Coupling)=jointEdge sw e ∧
      G.symm q=u ∧ B q=B₀ ∧
      (∀ v∈ball q (2*R), AnalyticAt ℂ G.symm v ∧ AnalyticAt ℂ B v ∧
        jointEdge sw e (G.symm v)=v ∧ B v=Frontier.ratioB (jointLine sw (G.symm v)) ∧
        (G.symm v).1≠0 ∧ S (jointLine sw (G.symm v))≠0 ∧ T (jointLine sw (G.symm v))≠0 ∧
        p (jointLine sw (G.symm v))^2≠1 ∧ ‖B v‖≤M ∧
        ‖(r:ℂ)-1‖/2<‖v.2-1‖ ∧ |(B v).im-B₀.im| < |B₀.im|/2) ∧
      ∀ v∈ball q R, ∀ i j : ℕ, ‖mixedDerivative i j B v‖ ≤
        ((i.factorial:ℝ)/R^i)*(((j.factorial:ℝ)/R^j)*M) := by
  intro u q B₀
  obtain ⟨ht,G,hG,hG',hG0,hA⟩ := physical_inverse hr sw hS hp he ha hrep
  have hq : G.symm q=u := by rw [←show G u=q from hG0];exact G.left_inv hG
  let J := jointLine sw ∘ G.symm
  let B := Frontier.ratioB ∘ J
  have hJ : J q=orientedLine r sw t := by rw [show J q=jointLine sw (G.symm q) from rfl,hq];rfl
  have hB0 : B q=B₀ := congrArg Frontier.ratioB hJ
  have hJA : AnalyticAt ℂ J q := (jointLine_analytic sw _).comp hA
  have hBA : AnalyticAt ℂ B q := by
    have hS' : S (J q)≠0 := hJ.symm ▸ hS
    exact (Doubled.transferB_analyticAt (K:=doubleMap (J q)) hS').comp (f:=doubleMap ∘ J)
      ((double_analytic _).comp hJA)
  have hT : T (orientedLine r sw t)≠0 := by
    intro h
    simp [Frontier.ratioB,h] at hB
  have htg : (G.symm q).1 ≠ 0 := by rw [hq];exact ht
  have cJ := hJA.continuousAt
  have hs' : ContinuousAt (fun v => S (J v)) q := by unfold S z;fun_prop
  have ht' : ContinuousAt (fun v => T (J v)) q := by unfold T w;fun_prop
  have hp' : ContinuousAt (fun v => p (J v)^2) q := (hs'.mul ht').pow 2
  have hs0 : S (J q)≠0 := hJ.symm ▸ hS
  have ht0 : T (J q)≠0 := hJ.symm ▸ hT
  have hp0 : p (J q)^2≠1 := hJ.symm ▸ hp
  have hnr : 0<‖(r:ℂ)-1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (by exact_mod_cast hr'))
  have hrb : ∀ᶠ v : Coupling in 𝓝 q,‖(r:ℂ)-1‖/2<‖v.2-1‖ :=
    (show ContinuousAt (fun v : Coupling=>‖v.2-1‖) q by fun_prop).eventually
      (lt_mem_nhds (half_lt_self hnr))
  have hBb : ∀ᶠ v : Coupling in 𝓝 q, |(B v).im-B₀.im| < |B₀.im|/2 :=
    (show ContinuousAt (fun v => |(B v).im-B₀.im|) q from
        ((Complex.continuous_im.continuousAt.comp hBA.continuousAt).sub continuousAt_const).abs).eventually
      (gt_mem_nhds (show |(B q).im-B₀.im| < |B₀.im|/2 by
        rw [hB0,sub_self,abs_zero]; exact half_pos (abs_pos.mpr hB)))
  let M := ‖B₀‖+1
  have hM : ∀ᶠ v in 𝓝 q, ‖B v‖≤M :=
    (hBA.continuousAt.norm.eventually (gt_mem_nhds (show ‖B q‖<M by rw [hB0];dsimp [M];linarith))).mono
      fun _ h=>le_of_lt h
  have hright : ∀ᶠ v in 𝓝 q, jointEdge sw e (G.symm v)=v := by
    rw [←hG']
    exact G.eventually_right_inverse (show q∈G.target by rw [←show G u=q from hG0];exact G.map_source hG)
  have hsafe : ∀ᶠ v : Coupling in 𝓝 q, AnalyticAt ℂ G.symm v ∧ AnalyticAt ℂ B v ∧
        jointEdge sw e (G.symm v)=v ∧ B v=Frontier.ratioB (jointLine sw (G.symm v)) ∧
        (G.symm v).1≠0 ∧ S (J v)≠0 ∧ T (J v)≠0 ∧ p (J v)^2≠1 ∧ ‖B v‖≤M ∧
        ‖(r:ℂ)-1‖/2<‖v.2-1‖ ∧ |(B v).im-B₀.im| < |B₀.im|/2 := by
    filter_upwards [hA.eventually_analyticAt,hBA.eventually_analyticAt,hright,
      hA.continuousAt.fst.eventually_ne htg,hs'.eventually_ne hs0,ht'.eventually_ne ht0,
      hp'.eventually_ne hp0,hM,hrb,hBb] with v h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀
    exact ⟨h₁,h₂,h₃,rfl,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀⟩
  obtain ⟨R,hR,hpR⟩ := Metric.eventually_nhds_iff_ball.mp hsafe
  have hR' : 0<R/2 := half_pos hR
  refine ⟨ht,G,B,R/2,M,hR',by unfold M;positivity,hG',hq,hB0,?_,?_⟩
  · rw [show 2*(R/2)=R by ring]
    exact hpR
  · apply cauchy_bounds hR'
    rw [show 2*(R/2)=R by ring]
    intro v hv
    exact ⟨(hpR v hv).2.1,(hpR v hv).2.2.2.2.2.2.2.2.1⟩

end
end LinIsing.UISDC.FaceSigns
