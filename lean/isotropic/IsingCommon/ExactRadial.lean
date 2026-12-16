import IsingCommon.ExactStar

/-! The physical radial germ, including the β-independent prefactor
used in the reduced high-temperature series. -/
namespace LinIsing.ISO.Sharp.Five
noncomputable section
open Complex Filter Set MeasureTheory Metric Asymptotics
open BoundaryJets.Appendix BoundaryJets.RadialContinuation
open IsingBulk.AnisoF002.NegativeHT.Angular
open LinIsing.UISDC.Radial.Chart
open scoped BigOperators Topology Real
variable {n m : ℕ} {x q : ℝ} {σ : Sign}
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

def radialFifth (z : ℂ) := particleCoefficient .plus 5 (energy (sRadial z))
def radialFull (z : ℂ) := fullEnergy .high .plus (energy (sRadial z))
def radialPhysical (z : ℂ) := reduced .high (sRadial z)
def radialCoeff := (coefficient:ℂ) * (-I*(Real.sqrt 15:ℂ))^11

theorem radial_ident :
    ∀ᶠ z in 𝓝[rightRay] 0,
      radialFifth =ᶠ[𝓝 z] (fun w=> -fifthRef (φ w)) ∧
      radialFull =ᶠ[𝓝 z] (fun w=> -fullRef (φ w)) ∧
      radialPhysical =ᶠ[𝓝 z] (fun w=> -prefactor .high (sRadial w)*fullRef (φ w)) := by
  have ht : ∀ᶠ z in 𝓝 0, sRadial z≠0 := s_analytic.continuousAt.tendsto.eventually
    (eventually_ne_nhds (by rw [s_zero];exact star_ne))
  filter_upwards [φ_tendsto.eventually self_mem_nhdsWithin,nhdsWithin_le_nhds
    φ_analytic.eventually_analyticAt,nhdsWithin_le_nhds ht.eventually_nhds] with z hz ha hu
  have h : ∀ᶠ w in 𝓝 z,radialFifth w= -fifthRef (φ w) ∧ radialFull w= -fullRef (φ w) ∧
      radialPhysical w= -prefactor .high (sRadial w)*fullRef (φ w) := by
    filter_upwards [ha.continuousAt.tendsto.eventually (lower_open.mem_nhds hz),hu] with w hw hn
    have hE : ((1/2:ℝ):ℂ)+φ w∈slitEnergySet := by
      apply Or.inl
      simpa only [Complex.add_im,ofReal_im,zero_add] using (show (φ w).im<0 from hw).ne
    have e : energy (sRadial w)= -(((1/2:ℝ):ℂ)+φ w) := by rw [φ];push_cast;ring
    rw [radialFifth,radialFull,radialPhysical,reduced,ite_eq_right (fun h=>hn h.2),e,
      particle_reflection 5 hE,full_energy_reflection .high hE]
    norm_num [fifthRef,fullRef,parityCharacter,temperatureCharacter,signValue]
  exact ⟨h.mono (fun _ he=>he.1),h.mono (fun _ he=>he.2.1),h.mono (fun _ he=>he.2.2)⟩

theorem radial_factor :
    -1*deriv φ 0^11*(amplitude .minus (1/2) 5:ℂ)=radialCoeff := by
  rw [φ_deriv,radialCoeff,←normalized]
  push_cast
  ring

theorem radialGerms : LogGerm rightRay radialFifth 11 radialCoeff ∧
    LogGerm rightRay radialFull 11 radialCoeff ∧ LogGerm rightRay radialPhysical 11 BStar := by
  have hf := fifth_lower.transform right_slit (analyticAt_const (v:=(-1:ℂ)))
    φ_analytic φ_zero φ_ne φ_tendsto
  have hg := full_lower.transform right_slit (analyticAt_const (v:=(-1:ℂ)))
    φ_analytic φ_zero φ_ne φ_tendsto
  have ha : AnalyticAt ℂ (fun w=> -prefactor .high (sRadial w)) 0 :=
    ((physical_prefactor_unit .high star_off).1.comp_of_eq s_analytic s_zero).neg
  have hp := full_lower.transform right_slit ha φ_analytic φ_zero φ_ne φ_tendsto
  have e : -prefactor .high (sRadial 0)*deriv φ 0^11*(amplitude .minus (1/2) 5:ℂ)=BStar := by
    rw [s_zero,φ_deriv,BStar,←normalized];push_cast;ring
  rw [radial_factor] at hf hg
  rw [e] at hp
  simp only [neg_one_mul] at hf hg
  exact ⟨hf.congr (radial_ident.mono (fun _ h=>h.1.symm)),
    hg.congr (radial_ident.mono (fun _ h=>h.2.1.symm)),
    hp.congr (radial_ident.mono (fun _ h=>h.2.2.symm))⟩

def realExpansion (F : ℂ → ℂ) (A : ℂ) : Prop :=
  ∃ b : ℕ → ℂ,(∀ j<11,Tendsto (fun t:ℝ=>iteratedDeriv j F (t:ℂ)) (𝓝[>] 0) (𝓝 (b j))) ∧
    (fun t:ℝ=>F t-TaylorPart 11 b t-A*(t:ℂ)^11*(Real.log t:ℂ)) =O[𝓝[>] 0]
      (fun t=>t^11)

theorem real_of_germ {F : ℂ → ℂ} {A : ℂ} (hg : LogGerm rightRay F 11 A) :
    realExpansion F A := by
  obtain ⟨b,hb,h⟩ := hg.expansion right_slit
  refine ⟨b,fun j hj=>(hb j hj).comp right_tendsto,?_⟩
  have hl := h 1 one_ne_zero (by simpa only [one_mul] using right_tendsto)
  simp only [one_mul] at hl
  apply hl.congr'
  · filter_upwards [self_mem_nhdsWithin] with t ht
    rw [←Complex.ofReal_log (show 0<t from ht).le]
  · filter_upwards [self_mem_nhdsWithin] with t ht
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht]

theorem physical_radial : realExpansion radialFifth radialCoeff ∧
    realExpansion radialFull radialCoeff ∧ realExpansion radialPhysical BStar :=
  ⟨real_of_germ radialGerms.1,real_of_germ radialGerms.2.1,real_of_germ radialGerms.2.2⟩

end
end LinIsing.ISO.Sharp.Five

