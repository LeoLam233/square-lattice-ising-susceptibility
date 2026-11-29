import IsingCommon.UISDCEqualProofIntervalHead
import IsingCommon.UISDCEqualProofSharpManuscript

/-! UISDC 1992–1999. Use §6 at n itself. Identify exactly the selected
positive particle enumeration with the genuine filtered n-start series;
on the ray the lower true energy jets have linear increments. -/
namespace LinIsing.UISDC.Radial.Chart
noncomputable section
open Set Filter Complex Metric ISO EqualRatio Arithmetic Asymptotics
open IsingManuscript.UISDC
open scoped Topology BigOperators
set_option maxHeartbeats 1300000

def resonantEnergyTail (D : PrimeFamily) := Collar.tail (some D.high) (particle D)
  (fun N => Angular.signedIsotropicCoefficient N false)

def primeRadialEnergy (D : PrimeFamily) := energyOnRadius (E D) (zeta D)

theorem selected_signed_interval {D : PrimeFamily} (hD : Admissible D) :
    E D∈Ioo 0 2 ∨ E D∈Ioo (-2) 0 := by
  obtain ⟨hl,hr,hn,_⟩:=selected_energy_and_curvature hD
  exact (lt_or_gt_of_ne hn).elim (fun h => Or.inr ⟨hl,h⟩) (fun h => Or.inl ⟨h,hr⟩)

theorem selected_regular_head {D : PrimeFamily} (hD : Admissible D) :
    ∃ G : ℂ→ℂ,∃ R>0,AnalyticOnNhd ℂ G (ball (E D:ℂ) R) ∧
      EqOn G (finiteParticleHead (physicalPhase D.high) .plus (particle D-2)) (ball (E D:ℂ) R∩openUpper) := by
  apply physical_head_selected_disk D.high false (selected_signed_interval hD)
  intro i hi
  let N:=particleNumber (physicalPhase D.high) i
  have hN : 0<N:=by cases h:D.high <;> simp [N,physicalPhase,particleNumber,h]
  have hn:=selected_particle_ge hD
  have hab : N<particle D:=by change N≤particle D-2 at hi;omega
  have hp : N%2=particle D%2:=by
    have h':=selected_parity hD
    cases h:D.high <;> simp [N,physicalPhase,particleNumber,h] at * <;> omega
  rcases selected_signed_interval hD with h|h
  · simpa [signedHeadAvoids,h.1] using smaller_plus_exceptions hD hN hab hp
  · have ho : Odd N:=Nat.odd_iff.mpr (hp.trans (Nat.odd_iff.mp (reflected_admissible_angle hD h.2).2))
    have hre : reflectedMomentum N false=true:=by simp [reflectedMomentum,Nat.not_even_iff_odd.mpr ho]
    simpa only [signedHeadAvoids,ite_eq_right (not_lt.mpr h.2.le),hre,N] using reflected_lower_exceptions hD ho hab hp

theorem resonant_tail_eq {D : PrimeFamily} (hD : Admissible D) {w : ℂ} (hw : w∈slitEnergySet) :
    resonantEnergyTail D w=tailEnergy (physicalPhase D.high) .plus (particle D-2) w := by
  have hn3 : 3≤particle D:=by have :=hD.2.1;unfold particle;split <;> omega
  have he : particle D-2+2=particle D:=by omega
  have hp : (particle D-2)%2=1 ↔ D.high=true:=by
    rw [←selected_parity hD];omega
  simpa only [he,resonantEnergyTail,momentumCharacter,Bool.false_eq_true,ite_false] using parity_tail_exact D.high false (n:=particle D-2) (by omega) hp hw

theorem prime_energy_at_zero (D : PrimeFamily) : primeRadialEnergy D 0=(E D:ℂ) := by
  simp [primeRadialEnergy,energyOnRadius,radialDisplacement]

theorem prime_energy_linear (D : PrimeFamily) : AnalyticAt ℂ (primeRadialEnergy D) 0 ∧
    deriv (primeRadialEnergy D) 0=2*I*(Real.sin (theta D):ℂ) := by
  refine ⟨analyticAt_const.add (radial_energy_analytic _),?_⟩
  let ζ:=zeta D
  have U : HasDerivAt (primeRadialEnergy D) (ζ-ζ⁻¹) 0:=by
    have hId:=hasDerivAt_id (0:ℂ)
    have hd:=((hId.const_mul ζ).sub ((hId.const_mul ζ⁻¹).div (hId.const_add 1) (by norm_num))).const_add (E D:ℂ)
    change HasDerivAt (fun x : ℂ => (E D:ℂ)+(ζ*x-ζ⁻¹*x/(1+x))) (ζ-ζ⁻¹) 0
    convert hd using 1 <;> norm_num
  rw [U.deriv]
  have hu : Complex.normSq ζ=1:=by rw [Complex.normSq_eq_norm_sq,selected_unit_norm,one_pow]
  have hIm : ζ.im=Real.sin (theta D):=exp_ofReal_mul_I_im _
  apply Complex.ext <;> simp only [Complex.sub_re,Complex.sub_im,Complex.inv_re,Complex.inv_im,hu,div_one,
    Complex.mul_re,Complex.mul_im,Complex.re_ofNat,Complex.im_ofNat,Complex.I_re,Complex.I_im,
    Complex.ofReal_re,Complex.ofReal_im,hIm] <;> ring

theorem analytic_real_increment {f : ℂ→ℂ} (hf : AnalyticAt ℂ f 0) :
    radialRemainder (fun t : ℝ => f (t:ℂ)-f 0) id := by
  have h:=hf.differentiableAt.isBigO_sub.comp_tendsto positive_cast_tendsto
  obtain ⟨C,hh⟩:=isBigO_iff.mp h
  apply IsBigO.of_bound C
  filter_upwards [hh] with t ht
  simpa only [Function.comp_apply,sub_zero,Complex.norm_real,id_eq] using ht

theorem modulus_linear_on_ray {x a b Y : ℝ} (ha : a<x) (hb : x<b) (hY : 0<Y)
    {W S : ℂ→ℂ} (hw : AnalyticAt ℂ W 0) (hw₀ : W 0=(x:ℂ))
    (hIn : ∀ᶠ t : ℝ in 𝓝[>] 0,W (t:ℂ)∈Collar.inside a b Y)
    (hL : Collar.modulusOn (fun z (_ : Unit) => S z) (Collar.strip a b Y) univ id) :
    radialRemainder (fun t : ℝ => S (W (t:ℂ))-S (x:ℂ)) id := by
  obtain ⟨C,_,δ,hδ,hmod⟩:=hL
  have hx : (x:ℂ)∈Collar.strip a b Y:=by simpa [Collar.strip] using And.intro (And.intro ha.le hb.le) (And.intro (le_refl (0:ℝ)) hY.le)
  have ht : Tendsto (fun t : ℝ => W (t:ℂ)) (𝓝[>] 0) (𝓝 (x:ℂ)):=hw₀ ▸ hw.continuousAt.tendsto.comp positive_cast_tendsto
  have H : (fun t : ℝ => S (W (t:ℂ))-S (x:ℂ))=O[𝓝[>] 0] (fun t : ℝ => W (t:ℂ)-W 0) := by
    apply IsBigO.of_bound C
    filter_upwards [hIn,ht.eventually (ball_mem_nhds _ hδ)] with t hin hnear
    by_cases he : W (t:ℂ)=(x:ℂ)
    · simp [he,hw₀]
    · simpa only [id_eq,hw₀,dist_eq_norm] using hmod () (mem_univ _) _ hin.1 _ hx he hnear
  exact H.trans (analytic_real_increment hw)

theorem resonant_budget_traces {D : PrimeFamily} (hD : Admissible D) :
    let m:=highestTailDerivative (particle D)
    let W:=primeRadialEnergy D
    ∃ a b Y : ℝ,a<E D ∧ E D<b ∧ 0<Y ∧ ∃ S : ℕ→ℂ→ℂ,
      (∀ i≤m,ContinuousOn (S i) (Collar.strip a b Y) ∧
        EqOn (S i) (iteratedDeriv i (resonantEnergyTail D)) (Collar.inside a b Y) ∧
        Tendsto (fun t : ℝ => S i (W (t:ℂ))) (𝓝[>] 0) (𝓝 (S i (E D:ℂ)))) ∧
      Collar.modulusOn (fun z (_ : Unit) => S m z) (Collar.strip a b Y) univ (Collar.edgeModulus (particle D)) ∧
      ∀ i<m,radialRemainder (fun t : ℝ => S i (W (t:ℂ))-S i (E D:ℂ)) id := by
  intro m W
  obtain ⟨a₀,b₀,ha,hb,hI⟩ : ∃ a b : ℝ,a<E D ∧ E D<b ∧ ((0<a ∧ b<2) ∨ (-2<a ∧ b<0)) := by
    rcases selected_signed_interval hD with h|h
    · exact ⟨E D/2,(E D+2)/2,by linarith [h.1],by linarith [h.2],Or.inl ⟨by linarith [h.1],by linarith [h.2]⟩⟩
    · exact ⟨(-2+E D)/2,E D/2,by linarith [h.1],by linarith [h.2],Or.inr ⟨by linarith [h.1],by linarith [h.2]⟩⟩
  let a:=(a₀+E D)/2
  let b:=(b₀+E D)/2
  have ha' : a₀<a:=by dsimp [a];linarith
  have ha'' : a<E D:=by dsimp [a];linarith
  have hb' : b<b₀:=by dsimp [b];linarith
  have hb'' : E D<b:=by dsimp [b];linarith
  obtain ⟨Y,hY,_,_,H⟩:=manuscript_isotropic_budget a₀ b₀ (ha.le.trans hb.le) hI (particle D) (selected_particle_ge hD)
  obtain ⟨_,_,hS⟩:=H false
  obtain ⟨S,hJ,hM⟩:=hS (some D.high)
  obtain ⟨hM,hlow⟩:=hM a b (Y/2) ha' (ha''.le.trans hb''.le) hb' (half_pos hY) (half_lt_self hY)
  have sub := strip_mono ha'.le hb'.le (half_le_self hY.le)
  have hx : (E D:ℂ)∈Collar.strip a b (Y/2):=by
    simpa [Collar.strip] using And.intro (And.intro ha''.le hb''.le) (And.intro (le_refl (0:ℝ)) (half_pos hY).le)
  obtain ⟨ht,hin⟩:=radius_enters_strip ha'' hb'' (half_pos hY) (selected_zeta_data hD).2.2.1
  refine ⟨a,b,Y/2,ha'',hb'',half_pos hY,S,?_,hM,?_⟩
  · intro i hm
    obtain ⟨hC,he,_⟩:=hJ i hm
    exact ⟨hC.mono sub,fun _ hz => he ⟨sub hz.1,hz.2⟩,((hC.mono sub) _ hx).tendsto.comp ht⟩
  · intro i hi
    exact modulus_linear_on_ray ha'' hb'' (half_pos hY) (prime_energy_linear D).1 (prime_energy_at_zero D) hin (hlow i hi)

end
end LinIsing.UISDC.Radial.Chart
