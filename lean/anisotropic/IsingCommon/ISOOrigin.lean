import IsingCommon.ISOSmallParticle
import IsingCommon.ISOOneParticle
import IsingCommon.ISOEnergyAnalytic
import Mathlib.Analysis.Complex.RemovableSingularity

/-! The high-temperature removable origin is proved by isolating
the actual one-particle term, not by the pointwise value assigned there.
ISO 77–84,221–224. -/
namespace LinIsing.ISO

noncomputable section
open Set Metric Filter
open scoped Topology BigOperators

def highHigher (s : ℂ) : ℂ := ∑' k,particleCoefficient .plus (particleNumber .high (k+1)) (energy s)

theorem high_near_origin_split {s : ℂ} (hs : s≠0) (ht : ‖s‖≤1/16) :
    fullEnergy .high .plus (energy s)=s/(1-s)^2+highHigher s ∧ ‖highHigher s‖≤6*(8*‖s‖)^2 := by
  let t := 8*‖s‖
  let f := fun k : ℕ => particleCoefficient .plus (particleNumber .high k) (energy s)
  let g := fun k : ℕ => (3*t^2)*(1/2:ℝ)^k
  have ht0 : 0≤t := by dsimp [t]; positivity
  have ht' : t≤1/2 := by dsimp [t]; linarith
  have hg : HasSum g (6*t^2) := by
    have h := (hasSum_geometric_of_lt_one (by norm_num : 0≤(1/2:ℝ)) (by norm_num : (1/2:ℝ)<1)).mul_left (3*t^2)
    convert h using 1
    ring
  have hB (k : ℕ) : ‖f (k+1)‖≤g k := by
    let n := particleNumber .high (k+1)
    have hn : k+2≤n*n := by dsimp [n,particleNumber]; nlinarith
    have hfac : 1≤(n.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos n
    have hb := small_particle_bound n (physical_phase_order_positive _ _) .plus hs (by linarith)
    calc
      _ ≤ 3*t^(n*n)/(n.factorial:ℝ) := hb
      _ ≤ 3*t^(n*n) := div_le_self (by positivity) hfac
      _ ≤ 3*t^(k+2) := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one ht0 (by linarith) hn) (by norm_num)
      _ = (3*t^2)*t^k := by rw [pow_add]; ring
      _ ≤ g k := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht0 ht' k) (by positivity)
  have habs : Summable (fun k => ‖f (k+1)‖) := hg.summable.of_nonneg_of_le (fun _ => norm_nonneg _) hB
  have hnf : Summable f := (summable_nat_add_iff 1).mp habs.of_norm
  have hE := energy_mem_slit hs (by linarith)
  have h1s : 1-s≠0 := by
    intro h; have := (sub_eq_zero.mp h).symm; rw [this,norm_one] at ht; linarith
  have hrewrite : (energy s-2)⁻¹=s/(1-s)^2 := by
    have hq : energy s-2=(1-s)^2/s := by dsimp [energy]; field_simp [hs]; ring
    rw [hq,inv_div]
  constructor
  · change (∑' k,f k)=_
    rw [hnf.tsum_eq_zero_add]
    have h0 : f 0=s/(1-s)^2 := by
      change particleCoefficient .plus 1 (energy s)=_
      rw [one_particle_exact hE,show signValue .plus=1 by rfl,mul_one,hrewrite]
    rw [h0]
    rfl
  · exact (norm_tsum_le_tsum_norm habs).trans ((habs.tsum_le_tsum hB hg.summable).trans_eq hg.tsum_eq)

theorem high_root_factor_analytic {s : ℂ} (hs : ‖s‖<1) :
    AnalyticAt ℂ (fun z : ℂ => (1-z^4)^(4⁻¹:ℂ)) s := by
  have hp : ‖s^4‖<1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hs (by decide)
  have hs' : 1-s^4∈Complex.slitPlane := Or.inl (by rw [Complex.sub_re,Complex.one_re]; linarith [Complex.re_le_norm (s^4)])
  exact (analyticAt_const.sub (analyticAt_id.pow 4)).cpow analyticAt_const hs'

theorem physical_reduced_analytic_off_zero {p : Phase} {s : ℂ} (hdom : s∈complexDomain p) (hs : s≠0) :
    AnalyticAt ℂ (reduced p) s := by
  have hsn : ‖s‖≠1 := by cases p with
    | high => exact (show ‖s‖<1 from hdom).ne
    | low => exact (show 1<‖s‖ from hdom).ne'
  have hE := energy_mem_slit hs hsn
  have he : AnalyticAt ℂ energy s := analyticAt_id.add (analyticAt_id.inv hs)
  have hf := (fullEnergy_analytic p .plus _ hE).comp (f:=energy) he
  have hp : AnalyticAt ℂ (prefactor p) s := by
    cases p with
    | high => exact (high_root_factor_analytic hdom).div analyticAt_id hs
    | low =>
      have hi : ‖s⁻¹‖<1 := by rw [norm_inv]; exact (inv_lt_one₀ (norm_pos_iff.mpr hs)).mpr hdom
      exact (high_root_factor_analytic hi).comp (f:=fun z : ℂ => z⁻¹) (analyticAt_id.inv hs)
  apply (hp.mul hf).congr
  filter_upwards [isOpen_ne.mem_nhds hs] with z hz
  exact (ite_eq_right (fun h : p=.high ∧ z=0 => hz h.2)).symm

theorem high_reduced_continuous_origin : ContinuousAt (reduced .high) 0 := by
  let P := fun z : ℂ => (1-z^4)^(4⁻¹:ℂ)
  have hP := (high_root_factor_analytic (s:=0) (by simp)).continuousAt
  have hPv : P 0=1 := by simp [P]
  have hPt : Tendsto P (𝓝[≠] (0:ℂ)) (𝓝 1) := by
    rw [←hPv]
    exact hP.tendsto.mono_left nhdsWithin_le_nhds
  have hs : ∀ᶠ s in 𝓝[≠] (0:ℂ), s≠0 := self_mem_nhdsWithin
  have hnorm : ∀ᶠ s in 𝓝[≠] (0:ℂ), ‖s‖≤1/16 := by
    have h : ∀ᶠ z in 𝓝[≠] (0:ℂ), z∈closedBall (0:ℂ) (1/16) := nhdsWithin_le_nhds (closedBall_mem_nhds (0:ℂ) (show 0<(1/16:ℝ) by norm_num))
    simpa using h
  have ht : Tendsto (fun s : ℂ => highHigher s /s) (𝓝[≠] 0) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    apply squeeze_zero' (g:=fun s : ℂ => (384:ℝ)*‖s‖) (Eventually.of_forall fun _ => norm_nonneg _)
    · filter_upwards [hs,hnorm] with s hs' hn
      rw [norm_div]
      apply (div_le_iff₀ (norm_pos_iff.mpr hs')).mpr
      exact (high_near_origin_split hs' hn).2.trans_eq (show 6*(8*‖s‖)^2=(384*‖s‖)*‖s‖ by ring)
    · exact (show Tendsto (fun s : ℂ => (384:ℝ)*‖s‖) (𝓝 0) (𝓝 0) by
        have hc : Continuous (fun s : ℂ => (384:ℝ)*‖s‖) := by fun_prop
        simpa using hc.tendsto (0:ℂ)).mono_left nhdsWithin_le_nhds
  have hrat : Tendsto (fun s : ℂ => ((1-s)^2)⁻¹) (𝓝[≠] 0) (𝓝 1) := by
    have h : ContinuousAt (fun s : ℂ => ((1-s)^2)⁻¹) 0 := by fun_prop (disch := norm_num)
    simpa using h.tendsto.mono_left nhdsWithin_le_nhds
  rw [continuousAt_iff_punctured_nhds]
  rw [show reduced .high 0=1 by simp [reduced]]
  apply (show Tendsto (fun s : ℂ => P s*(((1-s)^2)⁻¹+highHigher s/s)) (𝓝[≠] 0) (𝓝 1) from by
    simpa using hPt.mul (hrat.add ht)).congr'
  filter_upwards [hs,hnorm] with s h hn
  rw [reduced,ite_eq_right (fun g => h g.2),(high_near_origin_split h hn).1]
  change _=P s/s*(s/(1-s)^2+highHigher s)
  field_simp [h]

theorem physical_domains : ReducedDomainsContract := by
  refine ⟨?_,by simp [reduced]⟩
  intro p s hdom
  by_cases h : s=0
  · subst s
    cases p with
    | high =>
      apply Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt _ high_reduced_continuous_origin
      have hU : {z : ℂ | ‖z‖<1}∈𝓝 (0:ℂ) := (isOpen_lt continuous_norm continuous_const).mem_nhds (by simp)
      filter_upwards [(Filter.Eventually.filter_mono nhdsWithin_le_nhds (show ∀ᶠ z in 𝓝 (0:ℂ), ‖z‖<1 from hU)),self_mem_nhdsWithin (s:={0}ᶜ)] with z hz hn
      exact (physical_reduced_analytic_off_zero (p:=.high) hz hn).differentiableAt
    | low => norm_num [complexDomain] at hdom
  · exact physical_reduced_analytic_off_zero hdom h

end
end LinIsing.ISO
