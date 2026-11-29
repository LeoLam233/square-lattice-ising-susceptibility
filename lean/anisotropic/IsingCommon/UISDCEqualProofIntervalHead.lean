import IsingCommon.UISDCEqualProofArcCore
import IsingCommon.UISDCEqualProofPhysicalCollars

/-! UISDC 1631–1657. The finite exceptional set is tested only at the
actual positive orders of the specified physical parity. At negative
energy the reflection changes both appearances of the momentum sign. -/
namespace LinIsing.UISDC.Radial.Chart
noncomputable section
open Set Filter Complex Metric Asymptotics ISO EqualRatio
open IsingManuscript.UISDC
open scoped Topology BigOperators ComplexConjugate
set_option maxHeartbeats 900000

def signedHeadAvoids (neg : Bool) (N : ℕ) (x : ℝ) :=
  if 0<x then x∉signedExceptions neg N else -x∉signedExceptions (reflectedMomentum N neg) N

theorem selected_signed_head_term (neg : Bool) {N : ℕ} {x : ℝ} (hx : x∈Ioo 0 2 ∨ x∈Ioo (-2) 0)
    (he : signedHeadAvoids neg N x) :
    ∃ g : ℂ → ℂ,∃ R>0,AnalyticOnNhd ℂ g (ball (x:ℂ) R) ∧
      EqOn g (Angular.signedIsotropicCoefficient N neg) (ball (x:ℂ) R∩openUpper) := by
  rcases hx with hx|hx
  · exact signed_regular_coefficient neg hx.1 hx.2 (by simpa [signedHeadAvoids,hx.1] using he)
  · obtain ⟨G,R,hR,hA,hG⟩:=signed_regular_coefficient (reflectedMomentum N neg) (neg_pos.mpr hx.2) (by linarith [hx.1])
      (by simpa [signedHeadAvoids,not_lt.mpr hx.2.le] using he)
    have href {z : ℂ} (hz : z∈ball (x:ℂ) R) : reflectedEnergy z∈ball ((-x:ℝ):ℂ) R:=by
      change dist (reflectedEnergy z) ((-x:ℝ):ℂ)<R
      rw [show ((-x:ℝ):ℂ)=reflectedEnergy (x:ℂ) by simp [reflectedEnergy],reflected_energy_norm]
      exact hz
    refine ⟨fun z => (-1:ℂ)^N*conj (G (reflectedEnergy z)),R,hR,fun z hz => analyticAt_const.mul (reflected_analytic (hA _ (href hz))),?_⟩
    intro z hz
    rw [both_particle_upper_reflection hz.2 N neg]
    exact congrArg (fun c : ℂ => (-1:ℂ)^N*conj c) (hG ⟨href hz.1,by
      change 0<(reflectedEnergy z).im;simpa [reflectedEnergy] using (show 0<z.im from hz.2)⟩)

theorem physical_head_selected_disk (high neg : Bool) {x : ℝ} (hx : x∈Ioo 0 2 ∨ x∈Ioo (-2) 0) (K : ℕ)
    (he : ∀ i,particleNumber (physicalPhase high) i≤K → signedHeadAvoids neg (particleNumber (physicalPhase high) i) x) :
    ∃ G : ℂ→ℂ,∃ R>0,AnalyticOnNhd ℂ G (ball (x:ℂ) R) ∧
      EqOn G (finiteParticleHead (physicalPhase high) (momentumCharacter neg) K) (ball (x:ℂ) R∩openUpper) := by
  let p:=physicalPhase high
  let S:=headIndices p K
  have hh (i : ℕ) : ∃ f : ℂ→ℂ,i∈S →
      AnalyticAt ℂ f (x:ℂ) ∧ f=ᶠ[𝓝[openUpper] (x:ℂ)] particleCoefficient (momentumCharacter neg) (particleNumber p i) := by
    by_cases hi : i∈S
    · obtain ⟨g,R,hR,hg,hE⟩:=selected_signed_head_term neg hx (he i (Finset.mem_filter.mp hi).2)
      refine ⟨g,fun _ => ⟨hg _ (mem_ball_self hR),?_⟩⟩
      filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (x:ℂ) hR),self_mem_nhdsWithin (s:=openUpper)] with z hz hu
      exact (hE ⟨hz,hu⟩).trans (signed_common_coefficient (Or.inl (show 0<z.im from hu).ne') _ neg)
    · exact ⟨0,fun h => (hi h).elim⟩
  choose g hg using hh
  let G:=fun z : ℂ => ∑ i∈S,g i z
  have hG : AnalyticAt ℂ G (x:ℂ):=Finset.analyticAt_fun_sum _ (fun i hi => (hg i hi).1)
  have hEq : G=ᶠ[𝓝[openUpper] (x:ℂ)] finiteParticleHead p (momentumCharacter neg) K := by
    filter_upwards [(Filter.eventually_all_finset S).mpr (fun i hi => (hg i hi).2)] with z hz
    rw [finite_head_formula]
    exact Finset.sum_congr rfl hz
  obtain ⟨u,hu,hA⟩:=Metric.mem_nhds_iff.mp hG.eventually_analyticAt
  obtain ⟨v,hv,hB⟩:=Metric.mem_nhdsWithin_iff.mp hEq
  refine ⟨G,min u v,lt_min hu hv,fun z hz => hA (ball_subset_ball (min_le_left _ _) hz),?_⟩
  exact fun z hz => hB ⟨ball_subset_ball (min_le_right _ _) hz.1,hz.2⟩

theorem compact_real_head_glue {X : Set ℝ} (hX : IsCompact X) {f : ℂ→ℂ}
    (H : ∀ x∈X,∃ g : ℂ→ℂ,∃ ρ>0,AnalyticOnNhd ℂ g (ball (x:ℂ) ρ) ∧ EqOn g f (ball (x:ℂ) ρ∩openUpper)) :
    ∃ G : ℂ→ℂ,∃ R>0,∀ x∈X,AnalyticOnNhd ℂ G (ball (x:ℂ) R) ∧ EqOn G f (ball (x:ℂ) R∩openUpper) := by
  classical
  choose G ρ hρ hG hEq using (fun x : X => H x x.prop)
  let C:=fun x : X => ball ((x:ℝ):ℂ) (ρ x)
  obtain ⟨R,hR,hsub⟩:=lebesgue_number_lemma_of_metric (c:=C) (hX.image continuous_ofReal) (fun _ => isOpen_ball) (by
    rintro _ ⟨x,hx,rfl⟩;exact mem_iUnion.mpr ⟨⟨x,hx⟩,mem_ball_self (hρ _)⟩)
  have hchoose (x : ℝ) : ∃ F : ℂ→ℂ,x∈X → AnalyticOnNhd ℂ F (ball (x:ℂ) R) ∧ EqOn F f (ball (x:ℂ) R∩openUpper):=by
    by_cases hx:x∈X
    · obtain ⟨i,hi⟩:=hsub (x:ℂ) ⟨x,hx,rfl⟩
      exact ⟨G i,fun _ => ⟨(hG i).mono hi,(hEq i).mono (inter_subset_inter_left _ hi)⟩⟩
    · exact ⟨0,fun h => (hx h).elim⟩
  choose F hF using hchoose
  exact ⟨realDiskExtension X R F,R,hR,fun _ hx => (real_disk_extension_locally hF hx).2⟩

theorem disk_above_real {z : ℂ} {R : ℝ} (hz : 0≤z.im) (hR : z.im<R) : z∈ball (z.re:ℂ) R:=by
  rw [mem_ball,dist_eq_norm]
  rw [show z-(z.re:ℂ)=(z.im:ℂ)*I by linear_combination (Complex.re_add_im z).symm,norm_mul,norm_I,mul_one,
    Complex.norm_real,Real.norm_of_nonneg hz]
  exact hR

theorem manuscript_complete_energy_jets (high neg : Bool) {m r : ℕ} (hm : 2≤m)
    (hpar : m%2=1 ↔ high=true) (hr : 2*(r+1)<(m+2)^2-3) {a b : ℝ} (hab : a≤b)
    (hi : (0<a ∧ b<2) ∨ (-2<a ∧ b<0))
    (he : ∀ x∈Icc a b,∀ i,particleNumber (physicalPhase high) i≤m → signedHeadAvoids neg (particleNumber (physicalPhase high) i) x) :
    ∃ Y>0,∃ J : ℕ→ℂ→ℂ,∀ j≤r+1,ContinuousOn (J j) (Collar.strip a b Y) ∧
      EqOn (J j) (iteratedDeriv j (fullEnergy (physicalPhase high) (momentumCharacter neg))) (Collar.inside a b Y) := by
  let p:=physicalPhase high
  let σ:=momentumCharacter neg
  have hh (x : ℝ) (hx : x∈Icc a b) : x∈Ioo 0 2 ∨ x∈Ioo (-2) 0:=hi.elim
    (fun h => Or.inl ⟨h.1.trans_le hx.1,hx.2.trans_lt h.2⟩) (fun h => Or.inr ⟨h.1.trans_le hx.1,hx.2.trans_lt h.2⟩)
  obtain ⟨G,R,hR,hG⟩:=compact_real_head_glue isCompact_Icc (fun x hx => physical_head_selected_disk high neg (hh x hx) m (he x hx))
  obtain ⟨Y,hY,_,_,hB⟩:=manuscript_isotropic_budget a b hab hi (m+2) (by omega)
  obtain ⟨_,_,hS⟩:=hB neg
  obtain ⟨S,hjets,_⟩:=hS (some high)
  let d:=min Y (R/2)
  have hρ : 0<d:=lt_min hY (half_pos hR)
  have sub : Collar.strip a b d⊆Collar.strip a b Y:=strip_mono le_rfl le_rfl (min_le_left _ _)
  have hdom (z : ℂ) (hz : z∈Collar.strip a b d) : z∈ball (z.re:ℂ) R:=disk_above_real hz.2.1 (hz.2.2.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hR)))
  refine ⟨d,hρ,fun j z => iteratedDeriv j G z+S j z,?_⟩
  intro j hj
  obtain ⟨hT,het,_⟩:=hjets j (hj.trans ((highestTailDerivative_spec (by omega : 2≤m+2)).mp hr))
  have hgc : ContinuousOn (iteratedDeriv j G) (Collar.strip a b d):=fun z hz => (analytic_energy_derivative ((hG _ hz.1).1 z (hdom z hz)) j).continuousAt.continuousWithinAt
  refine ⟨hgc.add (hT.mono sub),?_⟩
  intro z hz
  have U : IsOpen (ball (z.re:ℂ) R∩openUpper):=isOpen_ball.inter (isOpen_lt continuous_const continuous_im)
  have hgf : G=ᶠ[𝓝 z] finiteParticleHead p σ m:=Filter.eventually_of_mem (U.mem_nhds ⟨hdom z hz.1,hz.2⟩) (fun _ h => (hG _ hz.1.1).2 h)
  have ht : Collar.tail (some high) (m+2) (fun N => Angular.signedIsotropicCoefficient N neg)=ᶠ[𝓝 z] tailEnergy p σ m :=
    Filter.eventually_of_mem ((isOpen_lt continuous_const continuous_im).mem_nhds hz.2) (fun w hw =>
      parity_tail_exact high neg (by omega) hpar (Or.inl (show 0<w.im from hw).ne'))
  rw [physical_jet_head_tail_split p σ m j (Or.inl (show 0<z.im from hz.2).ne')]
  exact congrArg₂ (·+·) (hgf.iteratedDeriv_eq j) ((het ⟨sub hz.1,hz.2⟩).trans (ht.iteratedDeriv_eq j))

end
end LinIsing.UISDC.Radial.Chart
