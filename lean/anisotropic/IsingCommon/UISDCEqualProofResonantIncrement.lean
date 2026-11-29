import IsingCommon.UISDCEqualProofResonantTailData

/-! UISDC 1992–1999. In the full radial derivative, the analytic head
and every subleading chain-rule term vary by O(epsilon). Isolate the
actual top energy derivative of the tail beginning at the first resonance. -/
namespace LinIsing.UISDC.Radial.Chart
noncomputable section
open Set Filter Complex Metric ISO Arithmetic EqualRatio Asymptotics
open IsingManuscript.UISDC
open scoped Topology BigOperators
set_option maxHeartbeats 1600000

theorem isolate_highest_increment {m : ℕ} {F : ℝ→ℂ} {H : ℂ→ℂ} {B : ℕ→ℂ→ℂ} {V : ℕ→ℝ→ℂ} {b : ℕ→ℂ}
    (hH : AnalyticAt ℂ H 0) (hB : ∀ i,AnalyticAt ℂ (B i) 0)
    (hV : ∀ i≤m,Tendsto (V i) (𝓝[>] 0) (𝓝 (b i))) (hd : ∀ i<m,radialRemainder (fun t => V i t-b i) id)
    (hF : ∀ᶠ t : ℝ in 𝓝[>] 0,F t=H (t:ℂ)+∑ i∈Finset.range (m+1),B i (t:ℂ)*V i t) :
    ∃ l : ℂ,Tendsto F (𝓝[>] 0) (𝓝 l) ∧ radialRemainder (fun t : ℝ => F t-l-B m 0*(V m t-b m)) id := by
  let l:=H 0+∑ i∈Finset.range (m+1),B i 0*b i
  have Hb (i) := (hB i).continuousAt.tendsto.comp positive_cast_tendsto
  have Hlim:=tendsto_finsetSum (Finset.range (m+1)) (fun i hi => (Hb i).mul (hV i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))))
  refine ⟨l,((hH.continuousAt.tendsto.comp positive_cast_tendsto).add Hlim).congr' (hF.mono fun _ e => e.symm),?_⟩
  have hVar (i) (hi : i≤m) : radialRemainder (fun t : ℝ => (B i (t:ℂ)-B i 0)*V i t) id := by
    simpa only [radialRemainder,Pi.mul_apply,mul_one] using (analytic_real_increment (hB i)).mul ((hV i hi).isBigO_one ℝ)
  have hSmall (i) (hi : i∈Finset.range m) : radialRemainder (fun t : ℝ => B i (t:ℂ)*V i t-B i 0*b i) id:=by
    apply ((hVar i (Finset.mem_range.mp hi).le).add ((hd i (Finset.mem_range.mp hi)).const_mul_left (B i 0))).congr' _ EventuallyEq.rfl
    exact Eventually.of_forall fun t => by dsimp;ring
  have E:=((analytic_real_increment hH).add (IsBigO.sum (s:=Finset.range m) hSmall)).add (hVar m le_rfl)
  apply E.congr' _ EventuallyEq.rfl
  filter_upwards [hF] with t ht
  rw [ht]
  simp only [l,Finset.sum_apply,Finset.sum_range_succ,Finset.sum_sub_distrib]
  ring

def resonantChainFactor (D : PrimeFamily) :=
  pFactor D.high (zeta D)*(2*I*(Real.sin (theta D):ℂ))^(highestTailDerivative (particle D))

theorem resonant_chain_nonzero {D : PrimeFamily} (hD : Admissible D) : resonantChainFactor D≠0 := by
  have h : pFactor D.high (zeta D)≠0:=by
    intro h
    exact (selected_amplitudes_ne_zero hD).2 (by simp [physicalAmplitude,h])
  exact mul_ne_zero h (pow_ne_zero _ (mul_ne_zero (mul_ne_zero (by norm_num) I_ne_zero) (Complex.ofReal_ne_zero.mpr (selected_zeta_data hD).2.2.1.ne')))

theorem resonant_chain_formula {D : PrimeFamily} (hD : Admissible D) {m : ℕ} {G : ℂ→ℂ} {R a b Y : ℝ}
    (hR : 0<R) (hg : AnalyticOnNhd ℂ G (ball (E D:ℂ) R))
    (he : EqOn G (finiteParticleHead (physicalPhase D.high) .plus (particle D-2)) (ball (E D:ℂ) R∩openUpper))
    (ha : a<E D) (hb : E D<b) (hY : 0<Y) {S : ℕ→ℂ→ℂ}
    (hs : ∀ i≤m,EqOn (S i) (iteratedDeriv i (resonantEnergyTail D)) (Collar.inside a b Y)) :
    let W:=primeRadialEnergy D
    let A:=radiusPrefactor D
    let H:=fun z => A z*G (W z)
    AnalyticAt ℂ H 0 ∧ ∀ᶠ t : ℝ in 𝓝[>] 0,
      iteratedDeriv m (g D) t=iteratedDeriv m H (t:ℂ)+
        ∑ i∈Finset.range (m+1),chainCoefficient A W m i (t:ℂ)*S i (W (t:ℂ)) := by
  intro W A H
  let T:=tailEnergy (physicalPhase D.high) .plus (particle D-2)
  let V:=fun z => A z*T (W z)
  have hW:= (prime_energy_linear D).1
  have hA:=radial_prefactor_zero hD
  have hH : AnalyticAt ℂ H 0:=hA.mul ((hg _ (mem_ball_self hR)).comp_of_eq hW (prime_energy_at_zero D))
  have hWlim : Tendsto (fun t : ℝ => W (t:ℂ)) (𝓝[>] 0) (𝓝 (E D:ℂ)) :=
    prime_energy_at_zero D ▸ hW.continuousAt.tendsto.comp positive_cast_tendsto
  have hU : IsOpen (ball (E D:ℂ) R∩openUpper):=isOpen_ball.inter (isOpen_lt continuous_const continuous_im)
  obtain ⟨_,hIn⟩:=radius_enters_strip ha hb hY (selected_zeta_data hD).2.2.1
  refine ⟨hH,?_⟩
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ)),hIn,hWlim.eventually (ball_mem_nhds _ hR),
    positive_cast_tendsto.eventually ((hA.eventually_analyticAt.and hW.eventually_analyticAt).and hH.eventually_analyticAt)]
    with t ht hin hball hAn
  have hRng : W (t:ℂ)∈ball (E D:ℂ) R∩openUpper:=⟨hball,hin.2⟩
  have hW' : AnalyticAt ℂ W (t:ℂ):=hAn.1.2
  have hA' : AnalyticAt ℂ A (t:ℂ):=hAn.1.1
  have hT : AnalyticAt ℂ T (W (t:ℂ)):=tailEnergy_analytic _ _ _ _ (Or.inl (show 0<(W (t:ℂ)).im from hin.2).ne')
  have hV : AnalyticAt ℂ V (t:ℂ):=hA'.mul (hT.comp hW')
  have same : g D=ᶠ[𝓝 t] (fun u : ℝ => (H+V) (u:ℂ)):=by
    have hwr : ContinuousAt (fun s : ℝ => W (s:ℂ)) t:=hW'.continuousAt.comp continuous_ofReal.continuousAt
    filter_upwards [Ioi_mem_nhds (show 0<t from ht),hwr (hU.mem_nhds hRng)] with s hs hE
    rw [(radius_at_positive hD hs).2.2]
    change A (s:ℂ)*fullEnergy (physicalPhase D.high) .plus (W (s:ℂ))=A (s:ℂ)*G (W (s:ℂ))+A (s:ℂ)*T (W (s:ℂ))
    rw [physical_head_tail_split _ _ (particle D-2) (Or.inl (show 0<(W (s:ℂ)).im from hE.2).ne'),←he hE,mul_add]
  have hRT : resonantEnergyTail D=ᶠ[𝓝 (W (t:ℂ))] T:=
    Filter.eventually_of_mem (slitEnergySet_open.mem_nhds (Or.inl (show 0<(W (t:ℂ)).im from hin.2).ne'))
      (fun _ hw => resonant_tail_eq hD hw)
  rw [same.iteratedDeriv_eq m,cast_complex_jets (H+V) (hAn.2.add hV) m,iteratedDeriv_add hAn.2.contDiffAt hV.contDiffAt]
  apply congrArg (iteratedDeriv m H (t:ℂ)+·)
  rw [show iteratedDeriv m V (t:ℂ)=_ from analytic_product_chain_jet A W T m hA' hW' hT]
  apply Finset.sum_congr rfl
  intro i hi
  exact congrArg (chainCoefficient A W m i (t:ℂ)*·) (((hs i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))) hin).trans (hRT.iteratedDeriv_eq i)).symm

theorem resonant_increment_before_scaling {D : PrimeFamily} (hD : Admissible D) :
    let m:=highestTailDerivative (particle D)
    let W:=primeRadialEnergy D
    ∃ a b Y : ℝ,a<E D ∧ E D<b ∧ 0<Y ∧ ∃ S : ℕ→ℂ→ℂ,
      (∀ i≤m,ContinuousOn (S i) (Collar.strip a b Y) ∧
        EqOn (S i) (iteratedDeriv i (resonantEnergyTail D)) (Collar.inside a b Y)) ∧
      Collar.modulusOn (fun z (_ : Unit) => S m z) (Collar.strip a b Y) univ (Collar.edgeModulus (particle D)) ∧
      ∃ l : ℂ,Tendsto (iteratedDeriv m (g D)) (𝓝[>] 0) (𝓝 l) ∧
        radialRemainder (fun t : ℝ => iteratedDeriv m (g D) t-l-resonantChainFactor D*(S m (W (t:ℂ))-S m (E D:ℂ))) id := by
  intro m W
  obtain ⟨a,b,Y,ha,hb,hY,S,hJ,hm,hL⟩:=resonant_budget_traces hD
  obtain ⟨G,R,hR,hG,he⟩:=selected_regular_head hD
  obtain ⟨hH,hF⟩:=resonant_chain_formula (m:=m) hD hR hG he ha hb hY (fun i hi => (hJ i hi).2.1)
  let B:=fun i => chainCoefficient (radiusPrefactor D) W m i
  have H:=isolate_highest_increment (analytic_energy_derivative hH m)
    (fun i => chain_coefficient_analytic (radial_prefactor_zero hD) (prime_energy_linear D).1 m i)
    (fun i hi => (hJ i hi).2.2) hL hF
  have Hm : B m 0=resonantChainFactor D:=by
    rw [show B m 0=radiusPrefactor D 0*(deriv W 0)^m from chain_coefficient_leading _ _ _ _]
    simp only [W,(prime_energy_linear D).2,radiusPrefactor,outward,add_zero,one_mul,resonantChainFactor,m]
  exact ⟨a,b,Y,ha,hb,hY,S,fun i hi => ⟨(hJ i hi).1,(hJ i hi).2.1⟩,hm,
    by obtain ⟨l,hl,h⟩:=H;exact ⟨l,hl,by simpa only [←Hm,B] using h⟩⟩

end
end LinIsing.UISDC.Radial.Chart
