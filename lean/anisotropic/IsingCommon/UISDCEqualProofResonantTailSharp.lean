import IsingCommon.UISDCEqualProofResonantIncrement

/-! UISDC 1992–1999. The two §6 moduli are attained by the true
physical signed parity series starting at the first resonant index
itself. Both nonzero coefficients include the original unit and the
noncritical radial energy derivative. -/
namespace LinIsing.UISDC.Radial.Chart
noncomputable section
open Set Filter Complex Metric ISO Arithmetic EqualRatio Asymptotics
open IsingManuscript.UISDC
open scoped Topology BigOperators
set_option maxHeartbeats 1400000

def primeIncrementScale (D : PrimeFamily) (t : ℝ) : ℝ := if D.high then t*Real.log t else Real.sqrt t
def primeIncrementCoefficient (D : PrimeFamily) : ℂ := if D.high then physicalAmplitude D else 2*physicalAmplitude D

theorem normalized_prime_increment {D : PrimeFamily} (hD : Admissible D) :
    let m:=highestTailDerivative (particle D)
    ∃ b : ℂ,Tendsto (iteratedDeriv m (g D)) (𝓝[>] 0) (𝓝 b) ∧
      radialRemainder (fun t : ℝ => iteratedDeriv m (g D) t-b-primeIncrementCoefficient D*(primeIncrementScale D t:ℂ)) id := by
  intro m
  let k:=radialDerivativeOrder (particle D)
  have hk : 2≤k:=by
    have hp:=hD.2.1
    have hn : 11≤particle D:=by unfold particle;split <;> omega
    have hsq : 121≤(particle D)^2:=by nlinarith only [hn]
    dsimp [k,radialDerivativeOrder];omega
  have hor : k=m+1+particle D%2:=radialOrder_eq_highestTail_add (selected_particle_ge hD)
  have hx:=(manuscript_sharp_radial D hD).2.2
  cases hp:D.high with
  | false =>
    have hop : particle D%2=0:=by simp [particle,hp]
    have he : m=k-1:=by omega
    simp only [hp,Bool.false_eq_true,ite_false] at hx
    obtain ⟨b,_,_,ht,hinc,_,_⟩:=hx
    refine ⟨b (k-1),by rw [he];exact ht _ (by omega),?_⟩
    simpa only [he,primeIncrementCoefficient,primeIncrementScale,hp,Bool.false_eq_true,ite_false] using hinc
  | true =>
    have hop : particle D%2=1:=(selected_parity hD).mpr hp
    have he : m=k-2:=by omega
    simp only [hp,ite_true] at hx
    obtain ⟨b,_,_,ht,_,hinc,_,_,_⟩:=hx
    refine ⟨b (k-2),by rw [he];exact ht _ (by omega),?_⟩
    apply hinc.congr' _ EventuallyEq.rfl
    exact Eventually.of_forall fun t => by
      simp only [he,primeIncrementCoefficient,primeIncrementScale,hp,ite_true,ofReal_mul,k];ring

theorem manuscript_resonant_tail_moduli {D : PrimeFamily} (hD : Admissible D) :
    let n:=particle D
    let m:=highestTailDerivative n
    let W:=primeRadialEnergy D
    let A:=primeIncrementCoefficient D/resonantChainFactor D
    A≠0 ∧ deriv W 0=2*I*(Real.sin (theta D):ℂ) ∧
      (if D.high then m=radialDerivativeOrder n-2 else m=radialDerivativeOrder n-1) ∧
      ∃ a b Y : ℝ,a<E D ∧ E D<b ∧ 0<Y ∧ ∃ S : ℕ→ℂ→ℂ,
        (∀ i≤m,ContinuousOn (S i) (Collar.strip a b Y) ∧ EqOn (S i) (iteratedDeriv i (resonantEnergyTail D)) (Collar.inside a b Y)) ∧
        Collar.modulusOn (fun z (_ : Unit) => S m z) (Collar.strip a b Y) univ (Collar.edgeModulus n) ∧
        (let Δ:=fun t : ℝ => S m (W (t:ℂ))-S m (E D:ℂ)
         radialRemainder (fun t : ℝ => Δ t-A*(primeIncrementScale D t:ℂ)) id ∧
           if D.high then ¬radialRemainder Δ id else ∀ α : ℝ,1/2<α → ¬radialRemainder Δ (fun t => t^α)) := by
  intro n m W A
  have hor : radialDerivativeOrder n=m+1+n%2:=radialOrder_eq_highestTail_add (selected_particle_ge hD)
  have hc:=resonant_chain_nonzero hD
  have hA : A≠0:=by
    apply div_ne_zero _ hc
    have h:=(selected_amplitudes_ne_zero hD).2
    cases hp:D.high <;> simp [primeIncrementCoefficient,hp,h]
  refine ⟨hA,(prime_energy_linear D).2,?_,?_⟩
  · cases hp:D.high with
    | false =>
      have hmod : n%2=0:=by simp [n,particle,hp]
      simp only [Bool.false_eq_true,ite_false];omega
    | true =>
      have hmod : n%2=1:=(selected_parity hD).mpr hp
      simp only [ite_true];omega
  obtain ⟨a,b,Y,ha,hb,hY,S,hJ,hmod,l,hl,htrans⟩:=resonant_increment_before_scaling hD
  obtain ⟨v,hv,hinc⟩:=normalized_prime_increment hD
  have he := tendsto_nhds_unique hv hl
  subst v
  let Δ:=fun t : ℝ => S m (W (t:ℂ))-S m (E D:ℂ)
  have hΔ : radialRemainder (fun t : ℝ => Δ t-A*(primeIncrementScale D t:ℂ)) id:=by
    apply ((hinc.sub htrans).const_mul_left (resonantChainFactor D)⁻¹).congr' _ EventuallyEq.rfl
    exact Eventually.of_forall fun t => by
      dsimp only [A,Δ,W,m,n,Pi.sub_apply]
      field_simp [hc]
      ring
  refine ⟨a,b,Y,ha,hb,hY,S,hJ,hmod,hΔ,?_⟩
  cases hp:D.high with
  | true =>
    simp only [ite_true]
    have hg : ∀ᶠ t in 𝓝[>] (0:ℝ),t*Real.log t≠0:=by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht using mul_ne_zero ht.1.ne' (Real.log_neg ht.1 ht.2).ne
    exact larger_modulus_excluded (B:=id) hA hg log_quotient_zero log_quotient_zero (by simpa only [primeIncrementScale,hp,ite_true] using hΔ)
  | false =>
    simp only [Bool.false_eq_true,ite_false]
    intro α hα
    have hg : ∀ᶠ t in 𝓝[>] (0:ℝ),Real.sqrt t≠0:=by
      filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with t ht using (Real.sqrt_pos.mpr ht).ne'
    obtain ⟨h₁,h₂⟩:=sqrt_quotient_limits hα
    exact larger_modulus_excluded (B:=id) hA hg h₁ h₂ (by simpa only [primeIncrementScale,hp,Bool.false_eq_true,ite_false] using hΔ)

end
end LinIsing.UISDC.Radial.Chart
