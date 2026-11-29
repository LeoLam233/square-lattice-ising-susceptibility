import IsingCommon.UISDCEqualProofPrimeObstruction
import IsingCommon.ISOEnergySymmetry

/-! UISDC 1970–1994, 2013–2065. The low-temperature series is even.
Conjugation on either physical scalar sheet uses the actual unit
prefactor and the physical signed angular integral. -/
namespace LinIsing.UISDC.Radial.Chart
noncomputable section
open Set Filter Complex Metric ISO EqualRatio Targets
open scoped Topology ContDiff ComplexConjugate
set_option maxHeartbeats 1000000

theorem physical_quarter_conj {s : ℂ} (hs : ‖s‖<1) :
    (1-(conj s)^4)^(4⁻¹:ℂ)=conj ((1-s^4)^(4⁻¹:ℂ)) := by
  have h : ‖s^4‖<1:=by rw [norm_pow];exact pow_lt_one₀ (norm_nonneg _) hs (by decide)
  have ha : (1-s^4).arg≠Real.pi:=(arg_lt_pi_iff.mpr (Or.inl (by
    rw [sub_re,one_re];linarith [(re_le_norm (s^4))]))).ne
  have he : conj (1-s^4)=1-(conj s)^4:=by simp
  rw [←he,conj_cpow _ _ ha,map_inv₀,show conj (4:ℂ)=4 from conj_ofReal 4]

theorem scalar_domain_conj (p : LinIsing.UISDC.Phase) {s : ℂ} (hs : s∈scalarDomain p) :
    conj s∈scalarDomain p := by
  cases p
  · simpa [scalarDomain,shortPhase,complexDomain] using hs
  · simpa [scalarDomain,shortPhase,complexDomain] using hs

theorem scalar_observable_conj (p : LinIsing.UISDC.Phase) {s : ℂ} (hs : s∈scalarDomain p) (h₀ : s≠0) :
    isoReduced p (conj s)=conj (isoReduced p s) := by
  have hn : ‖s‖≠1:=by cases p;exact (show ‖s‖<1 from hs).ne;exact (show 1<‖s‖ from hs).ne'
  have he:=full_energy_conj (shortPhase p) .plus (energy_mem_slit h₀ hn)
  have hE : energy (conj s)=conj (energy s):=by simp [energy]
  have hconj : conj s≠0:=(map_ne_zero (starRingEnd ℂ)).mpr h₀
  rw [normalized_angular_identity p (scalar_domain_conj p hs),normalized_angular_identity p hs]
  simp only [ISO.reduced,h₀,hconj,and_false,ite_false,hE,he,map_mul]
  congr 1
  cases p
  · change (1-(conj s)^4)^(4⁻¹:ℂ)/(conj s)=conj ((1-s^4)^(4⁻¹:ℂ)/s)
    rw [physical_quarter_conj hs,map_div₀]
  · change (1-(conj s)⁻¹^4)^(4⁻¹:ℂ)=conj ((1-s⁻¹^4)^(4⁻¹:ℂ))
    have hl : 1<‖s‖:=hs
    rw [←map_inv₀]
    exact physical_quarter_conj (by rw [norm_inv];exact (inv_lt_one₀ (zero_lt_one.trans hl)).mpr hl)

theorem scalar_low_even {s : ℂ} (hs : s∈scalarDomain .low) : isoReduced .low (-s)=isoReduced .low s := by
  have h : 1<‖s‖:=hs
  have hn : -s∈scalarDomain .low:=by change 1<‖-s‖;simpa using h
  have he:=full_energy_reflection .low (energy_mem_slit (norm_pos_iff.mp (zero_lt_one.trans h)) h.ne')
  have hE : energy (-s)= -energy s:=by simp [energy,add_comm]
  rw [normalized_angular_identity .low hn,normalized_angular_identity .low hs]
  simp only [shortPhase,ISO.reduced,reduceCtorEq,false_and,ite_false,prefactor,inv_neg,show (-s⁻¹)^4=s⁻¹^4 by ring,
    hE,he,temperatureCharacter,signValue,one_mul]

def scalarReflect (b : Bool) (s : ℂ) := if b then conj s else s

def signedScalar (n b : Bool) (s : ℂ) := if n then -scalarReflect b s else scalarReflect b s

theorem scalar_reflect_involution (b : Bool) (s : ℂ) : scalarReflect b (scalarReflect b s)=s := by cases b <;> simp [scalarReflect]

theorem signed_scalar_smooth (n b : Bool) : ContDiff ℝ ∞ (signedScalar n b) := by
  have hc : ContDiff ℝ ∞ (conj : ℂ→ℂ):=conjCLE.contDiff
  cases n <;> cases b
  exacts [contDiff_id,hc,contDiff_id.neg,hc.neg]

theorem scalar_reflect_smooth (b : Bool) : ContDiff ℝ ∞ (scalarReflect b) := signed_scalar_smooth false b

theorem signed_scalar_norm (n b : Bool) (s : ℂ) : ‖signedScalar n b s‖=‖s‖:=by
  cases n <;> cases b <;> simp [signedScalar,scalarReflect]

theorem signed_scalar_inside (p : LinIsing.UISDC.Phase) (n b : Bool) {s : ℂ} (hs : s∈scalarDomain p) :
    signedScalar n b s∈scalarDomain p := by cases p <;> simpa [scalarDomain,shortPhase,complexDomain,signed_scalar_norm] using hs

theorem signed_scalar_observable (p : LinIsing.UISDC.Phase) (n b : Bool) (hn : n=true→p=.low)
    {s : ℂ} (hs : s∈scalarDomain p) (h₀ : s≠0) :
    isoReduced p s=scalarReflect b (isoReduced p (signedScalar n b s)) := by
  have hf : isoReduced p (scalarReflect b s)=scalarReflect b (isoReduced p s) := by
    cases b
    · rfl
    · exact scalar_observable_conj p hs h₀
  have H : isoReduced p (signedScalar n b s)=isoReduced p (scalarReflect b s):=by
    cases n
    · rfl
    · have hp:=hn rfl
      subst p
      exact scalar_low_even (signed_scalar_inside .low false b hs)
  rw [H,hf,scalar_reflect_involution]

end
end LinIsing.UISDC.Radial.Chart
