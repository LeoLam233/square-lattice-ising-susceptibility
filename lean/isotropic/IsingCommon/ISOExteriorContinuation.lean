import IsingCommon.ISOBoundaryGrowth

/-! Analytic continuation from the original real low-temperature branch
preserves the single-valued exponential on the entire exterior.
The local representatives below are the usual definition of a
continuation of germs along a continuous parameter, in particular
along any path. -/
namespace LinIsing.ISO
noncomputable section
open Set Filter Complex Metric
open scoped Topology

theorem real_beta_radical (x : ℝ) : betaRadical (x:ℂ)=(Real.sqrt (1+x^2):ℂ) := by
  unfold betaRadical
  rw [Real.sqrt_eq_rpow,Complex.ofReal_cpow (show 0≤1+x^2 by positivity)]
  push_cast
  norm_num

theorem low_exp_analytic_outside {z : ℂ} (hz : z∈complexDomain .low) : AnalyticAt ℂ lowExponential z := by
  have h1 : 1<‖z‖ := hz
  have hn : z≠0 := by intro h; norm_num [h] at h1
  have hi : ‖z⁻¹‖<1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ h1
  have hsq : ‖(z⁻¹)^2‖<1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hi (by decide)
  have hsl : 1+(z⁻¹)^2∈Complex.slitPlane := Or.inl (by rw [Complex.add_re,Complex.one_re]; linarith [(abs_le.mp (Complex.abs_re_le_norm ((z⁻¹)^2))).1])
  exact analyticAt_id.add (analyticAt_id.mul ((analyticAt_const.add ((analyticAt_id.inv hn).pow 2)).cpow analyticAt_const hsl))

theorem exponential_real_initial {J x : ℝ} (hJ : 0<J) (hx : 1<x) :
    (fun z => Complex.exp (2*(J:ℂ)*highBeta J z))=ᶠ[𝓝 (x:ℂ)] lowExponential := by
  let X := (x:ℂ)
  have hpos : 0<x := zero_lt_one.trans hx
  have hx0 : X≠0 := Complex.ofReal_ne_zero.mpr hpos.ne'
  have hd : (2:ℂ)*(J:ℂ)≠0 := mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr hJ.ne')
  have hhigh : AnalyticAt ℂ betaRadical X :=
    (analyticAt_const.add (analyticAt_id.pow 2)).cpow analyticAt_const (Or.inl (by change 0<(1+(x:ℂ)^2).re; rw [Complex.add_re,Complex.one_re,←Complex.ofReal_pow,Complex.ofReal_re]; positivity))
  let r := fun z : ℂ => z*betaRadical z⁻¹
  have hlow : AnalyticAt ℂ r X := by
    have hf := low_exp_analytic_outside (z:=X) (show 1<‖X‖ by simpa [X,abs_of_pos hpos] using hx)
    have he : r=fun z => lowExponential z-z := by funext u; simp [r,lowExponential,betaRadical]
    rw [he]; exact hf.sub analyticAt_id
  have hp : r X=betaRadical X := by
    have h₁ : 0≤Real.sqrt (1+x^2) := Real.sqrt_nonneg _
    have h₂ : 0≤x*Real.sqrt (1+x⁻¹^2) := mul_nonneg hpos.le (Real.sqrt_nonneg _)
    have hs : (x*Real.sqrt (1+x⁻¹^2))^2=1+x^2 := by
      rw [mul_pow,Real.sq_sqrt (by positivity)]
      field_simp [hpos.ne']; ring
    have he : x*Real.sqrt (1+x⁻¹^2)=Real.sqrt (1+x^2) := by nlinarith [Real.sq_sqrt (by positivity : 0≤1+x^2)]
    dsimp [r,X]
    rw [←Complex.ofReal_inv,real_beta_radical,real_beta_radical,←Complex.ofReal_mul,he]
  have hs : betaRadical X+r X≠0 := by
    rw [hp,show betaRadical X=(Real.sqrt (1+x^2):ℂ) from real_beta_radical x]
    intro he; have hr := congrArg Complex.re he; simp at hr; linarith [Real.sqrt_pos_of_pos (by positivity : 0<1+x^2)]
  filter_upwards [(hhigh.continuousAt.add hlow.continuousAt).eventually_ne hs,eventually_ne_nhds hx0] with z hn hz
  have hr : (r z)^2=1+z^2 := by dsimp [r]; rw [mul_pow,beta_radical_squared]; field_simp [hz]; ring
  have hf : (betaRadical z-r z)*(betaRadical z+r z)=0 := by linear_combination beta_radical_squared z-hr
  have he := sub_eq_zero.mp ((mul_eq_zero.mp hf).resolve_right hn)
  have hn' : highExponential z≠0 := by intro h; have h' := high_exp_equation z; rw [h] at h'; norm_num at h'
  change Complex.exp ((2*(J:ℂ))*(Complex.log (highExponential z)/(2*(J:ℂ))))=z+r z
  rw [show (2*(J:ℂ))*(Complex.log (highExponential z)/(2*(J:ℂ)))=Complex.log (highExponential z) by rw [mul_comm,div_mul_cancel₀ _ hd],Complex.exp_log hn']
  change z+betaRadical z=z+r z
  rw [he]

def continuousGermContinuation {T : Type*} [TopologicalSpace T] (γ : T → ℂ) (G : T → ℂ → ℂ) : Prop :=
  ∀ t,∃ (U : Set ℂ) (b : ℂ → ℂ),IsOpen U ∧ γ t∈U ∧ AnalyticOnNhd ℂ b U ∧
    ∀ᶠ u in 𝓝 t,b=ᶠ[𝓝 (γ u)] G u

theorem exterior_beta_sheet_of_continuation {T : Type*} [TopologicalSpace T] [PreconnectedSpace T] {γ : T → ℂ}
    (hγ : Continuous γ) (hD : ∀ u,γ u∈complexDomain .low) {G : T → ℂ → ℂ} (hg : continuousGermContinuation γ G)
    {J x : ℝ} (hJ : 0<J) (hx : 1<x) (u₀ : T) (hstart : γ u₀=(x:ℂ)) (h₀ : G u₀=ᶠ[𝓝 (γ u₀)] highBeta J) (t : T) :
    (fun z => Complex.exp (2*(J:ℂ)*G t z))=ᶠ[𝓝 (γ t)] lowExponential := by
  let P := fun v : T => (fun z => Complex.exp (2*(J:ℂ)*G v z))=ᶠ[𝓝 (γ v)] lowExponential
  have hP₀ : P u₀ := by
    have H := h₀.fun_comp (fun w => Complex.exp (2*(J:ℂ)*w))
    exact H.trans (hstart ▸ exponential_real_initial hJ hx)
  have hnear (v : T) : ∀ᶠ u in 𝓝 v,(P v ↔ P u) := by
    obtain ⟨U,b,hU,hv,ha,hgerm⟩ := hg v
    have hT := (hU.inter (temperature_domain_open .low)).mem_nhds (show γ v∈U∩complexDomain .low from ⟨hv,hD v⟩)
    obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp hT
    let V := ball (γ v) r
    let B := fun z => Complex.exp (2*(J:ℂ)*b z)
    have hB : AnalyticOnNhd ℂ B V := fun z hz => (analyticAt_const.mul (ha z (hsub hz).1)).cexp
    have hL : AnalyticOnNhd ℂ lowExponential V := fun z hz => low_exp_analytic_outside (hsub hz).2
    have heq (a : T) (hz : γ a∈V) (hh : b=ᶠ[𝓝 (γ a)] G a) : P a ↔ EqOn B lowExponential V := by
      have he := hh.fun_comp (fun w => Complex.exp (2*(J:ℂ)*w))
      constructor
      · intro hp; exact hB.eqOn_of_preconnected_of_eventuallyEq hL (convex_ball _ _).isPreconnected hz (he.trans hp)
      · intro hp; exact he.symm.trans (Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) (fun _ h => hp h))
    have hv' := heq v (mem_ball_self hr) hgerm.self_of_nhds
    filter_upwards [hgerm,hγ.continuousAt.tendsto.eventually (ball_mem_nhds _ hr)] with u hu ht'
    exact hv'.trans (heq u ht' hu).symm
  have H := PreconnectedSpace.induction₂' (fun a b : T => P a → P b)
    (fun v => (hnear v).mono (fun _ h => ⟨h.mp,h.mpr⟩)) ⟨fun _ _ _ h h' => h' ∘ h⟩ u₀ t
  exact H hP₀

end
end LinIsing.ISO
