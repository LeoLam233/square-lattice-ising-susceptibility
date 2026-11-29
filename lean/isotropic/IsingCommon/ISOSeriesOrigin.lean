import IsingCommon.ISOOrigin
import IsingCommon.ISOInverseEnergy
import IsingCommon.ISOPhysical

/-! Source 88–94,518–521. The normalized particle series has an actual
analytic germ at w=0. The local inverse of s/(2(1+s²)) realizes the
punctured large-energy coordinate, and the original angular particle
estimate bounds both parity sums uniformly at the missing point. -/
namespace LinIsing.ISO
noncomputable section
open Filter Set Complex Metric
open scoped Topology

def normalizationCoordinate (s : ℂ) : ℂ := s/(2*(1+s^2))

theorem normalization_inverse_at_zero :
    ∃ g : ℂ → ℂ,AnalyticAt ℂ g 0 ∧ g 0=0 ∧
      ∀ᶠ w in 𝓝[≠] (0:ℂ),g w≠0 ∧ ‖g w‖≤1/16 ∧ energy (g w)=(2*w)⁻¹ := by
  let f := normalizationCoordinate
  have hf : AnalyticAt ℂ f 0 := analyticAt_id.div (analyticAt_const.mul (analyticAt_const.add (analyticAt_id.pow 2))) (by norm_num)
  have hD : HasDerivAt f (1/2) 0 := by
    have H := (hasDerivAt_id (0:ℂ)).div ((hasDerivAt_const (0:ℂ) 2).mul ((hasDerivAt_const (0:ℂ) 1).add ((hasDerivAt_id (0:ℂ)).pow 2))) (by norm_num)
    convert! H using 1
    norm_num [f,normalizationCoordinate]
  have hn : deriv f 0≠0 := by rw [hD.deriv]; norm_num
  let d := hf.hasStrictDerivAt
  let g := d.localInverse _ _ _ hn
  have h₀ : f 0=0 := by simp [f,normalizationCoordinate]
  have ha : AnalyticAt ℂ g 0 := h₀ ▸ hf.analyticAt_localInverse hn
  have hg : g 0=0 := (congrArg g h₀.symm).trans (d.eventually_left_inverse hn).self_of_nhds
  have hr : ∀ᶠ w in 𝓝 (0:ℂ),f (g w)=w := h₀ ▸ d.eventually_right_inverse hn
  have hsm : ∀ᶠ w in 𝓝 (0:ℂ),‖g w‖<1/16 := ha.continuousAt.norm.eventually_lt continuousAt_const (by rw [hg]; norm_num)
  refine ⟨g,ha,hg,?_⟩
  filter_upwards [Filter.Eventually.filter_mono nhdsWithin_le_nhds hr,Filter.Eventually.filter_mono nhdsWithin_le_nhds hsm,self_mem_nhdsWithin (s:={0}ᶜ)] with w hw hb hne
  have hgw : g w≠0 := by intro hh; rw [hh,h₀] at hw; exact hne hw.symm
  have hd : 1+(g w)^2≠0 := by
    intro hh
    have hv : f (g w)=0 := by simp [f,normalizationCoordinate,hh]
    exact hne (hw.symm.trans hv)
  refine ⟨hgw,hb.le,?_⟩
  calc
    energy (g w)=(2*f (g w))⁻¹ := by
      change g w+(g w)⁻¹=(2*(g w/(2*(1+(g w)^2))))⁻¹
      field_simp [hgw,hd]
      ring
    _=(2*w)⁻¹ := congrArg (fun z : ℂ => (2*z)⁻¹) hw

theorem small_full_energy_bound (p : Phase) {s : ℂ} (hs : s≠0) (ht : ‖s‖≤1/16) :
    ‖fullEnergy p .plus (energy s)‖≤6*(8*‖s‖) := by
  let t := 8*‖s‖
  let f := fun k : ℕ => particleCoefficient .plus (particleNumber p k) (energy s)
  let g := fun k : ℕ => (3*t)*(1/2:ℝ)^k
  have ht0 : 0≤t := by dsimp [t]; positivity
  have ht' : t≤1/2 := by dsimp [t]; linarith
  have hg : HasSum g (6*t) := by
    have h := (hasSum_geometric_of_lt_one (by norm_num : 0≤(1/2:ℝ)) (by norm_num : (1/2:ℝ)<1)).mul_left (3*t)
    convert h using 1; ring
  have hb (k : ℕ) : ‖f k‖≤g k := by
    let n := particleNumber p k
    have hn : k+1≤n*n := by cases p <;> dsimp [n,particleNumber] <;> nlinarith
    have hfac : 1≤(n.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos n
    have H := small_particle_bound n (physical_phase_order_positive _ _) .plus hs (by linarith)
    calc
      _ ≤ 3*t^(n*n)/(n.factorial:ℝ) := H
      _ ≤ 3*t^(n*n) := div_le_self (by positivity) hfac
      _ ≤ 3*t^(k+1) := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one ht0 (by linarith) hn) (by norm_num)
      _ = (3*t)*t^k := by rw [pow_succ]; ring
      _ ≤ g k := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht0 ht' k) (by positivity)
  have hsum : Summable (fun k => ‖f k‖) := hg.summable.of_nonneg_of_le (fun _ => norm_nonneg _) hb
  exact (norm_tsum_le_tsum_norm hsum).trans ((hsum.tsum_le_tsum hb hg.summable).trans_eq hg.tsum_eq)

theorem normalized_series_analytic_zero (p : Phase) :
    AnalyticAt ℂ (normalizedSeries p) 0 ∧ ∀ᶠ w in 𝓝[≠] (0:ℂ),normalizedSeries p w=fullEnergy p .plus ((2*w)⁻¹) := by
  have he : ∀ᶠ w in 𝓝[≠] (0:ℂ),normalizedSeries p w=fullEnergy p .plus ((2*w)⁻¹) :=
    by
      filter_upwards [self_mem_nhdsWithin (s:={0}ᶜ)] with w hw
      simp [normalizedSeries,show w≠0 from hw]
  obtain ⟨g,ha,h₀,hg⟩ := normalization_inverse_at_zero
  have hc : ContinuousAt (normalizedSeries p) 0 := by
    rw [continuousAt_iff_punctured_nhds,show normalizedSeries p 0=0 by simp [normalizedSeries],tendsto_zero_iff_norm_tendsto_zero]
    apply squeeze_zero' (g:=fun w => 6*(8*‖g w‖)) (Eventually.of_forall (fun _ => norm_nonneg _))
    · filter_upwards [hg,he] with w hw h
      rw [h,←hw.2.2]; exact small_full_energy_bound p hw.1 hw.2.1
    · have H : ContinuousAt (fun w => (6:ℝ)*(8*‖g w‖)) 0 := continuousAt_const.mul (continuousAt_const.mul ha.continuousAt.norm)
      simpa [h₀] using H.tendsto.mono_left nhdsWithin_le_nhds
  refine ⟨Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_ hc,he⟩
  filter_upwards [hg,self_mem_nhdsWithin (s:={0}ᶜ)] with w hw hne
  have hE : (2*w)⁻¹∈slitEnergySet := by rw [←hw.2.2]; exact energy_mem_slit hw.1 (by linarith [hw.2.1])
  have hF := fullEnergy_analytic p .plus _ hE
  have hφ : AnalyticAt ℂ (fun w : ℂ => (2*w)⁻¹) w := (analyticAt_const.mul analyticAt_id).inv (mul_ne_zero (by norm_num) hne)
  apply (hF.comp (f:=fun u : ℂ => (2*u)⁻¹) hφ).differentiableAt.congr_of_eventuallyEq
  exact (eventually_ne_nhds hne).mono (fun u hu => by simp [normalizedSeries,hu])

end
end LinIsing.ISO
