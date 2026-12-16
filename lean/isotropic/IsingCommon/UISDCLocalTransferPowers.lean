import IsingCommon.UISDCLocalTransferRate

/-! Actual per-angle inputs of the transfer proposition. The finite sum of
logs is derived from these data, including the factor N in its first
derivative; the coefficient itself is defined using the product Z^L. -/
namespace LinIsing.UISDC.Transfer
noncomputable section
open BoundaryJets.Tails Set Filter MeasureTheory Metric
open scoped BigOperators

structure Factors (d : ℕ) where
  amplitude : ℂ → (Fin (d+1) → ℝ) → ℂ
  gamma : Fin (d+1) → ℂ → ℝ → ℂ

def inputAngles (d : ℕ) (q₀ θ : ℝ) (x : Fin d → ℝ) (i : Fin (d+1)) : ℝ :=
  q₀+transferConstrainedAngles d θ x i

def transferProduct {d : ℕ} (F : Factors d) (q₀ θ : ℝ) (u : ℂ) (x : Fin d → ℝ) : ℂ :=
  ∏ i,Complex.exp (-F.gamma i u (inputAngles d q₀ θ x i))

def actualPower {d : ℕ} (F : Factors d) (ell : ℕ) (hl : ell≤d+1) (q₀ θ : ℝ) (L : ℕ) (u : ℂ) : ℂ :=
  ((d+1).factorial:ℂ)⁻¹*((2*Real.pi:ℝ):ℂ)⁻¹^d*
    ∫ x in fundamentalCube d, F.amplitude u (inputAngles d q₀ θ x)*(transferProduct F q₀ θ u x)^L*
      (transferSineWeight d ell hl θ x:ℂ)

/-- These are the original generic raw hypotheses on the actual per-angle
logs and divided numerator, apart from the measurability implicit in the angular integral. -/
structure DiskHypotheses {d : ℕ} (F : Factors d) (q₀ θ : ℝ) (z : ℂ) (ρ c E M : ℝ) : Prop where
  amplitude_analytic : ∀ x∈fundamentalCube d,
    AnalyticOnNhd ℂ (fun u => F.amplitude u (inputAngles d q₀ θ x)) (closedBall z ρ)
  gamma_analytic : ∀ i, ∀ x∈fundamentalCube d,
    AnalyticOnNhd ℂ (fun u => F.gamma i u (inputAngles d q₀ θ x i)) (closedBall z ρ)
  amplitude_measurable : ∀ u∈closedBall z ρ, AEStronglyMeasurable
    (fun x => F.amplitude u (inputAngles d q₀ θ x)) (transferMeasure d)
  gamma_measurable : ∀ i, ∀ u∈closedBall z ρ, AEStronglyMeasurable
    (fun x => F.gamma i u (inputAngles d q₀ θ x i)) (transferMeasure d)
  amplitude_bound : ∀ x∈fundamentalCube d, ∀ u∈closedBall z ρ,
    ‖F.amplitude u (inputAngles d q₀ θ x)‖≤E
  first_derivative : ∀ i, ∀ x∈fundamentalCube d, ∀ u∈closedBall z ρ,
    ‖deriv (fun w => F.gamma i w (inputAngles d q₀ θ x i)) u‖≤M
  attenuation : ∀ i, ∀ x∈fundamentalCube d, c*(z.im+(transferConstrainedAngles d θ x i)^2) ≤
    (F.gamma i z (inputAngles d q₀ θ x i)).re

private def aggregate {d : ℕ} {F : Factors d} {q₀ θ : ℝ} {z : ℂ} {ρ c E M : ℝ}
    (hρ : 0<ρ) (hc : 0<c) (hE : 0≤E) (hM : 0≤M) (hy : 0≤z.im)
    (h : DiskHypotheses F q₀ θ z ρ c E M) : TransferDiskInput d θ z where
  rho := ρ
  c := c
  y := z.im
  E := E
  M := ((d+1:ℕ):ℝ)*M
  rho_pos := hρ
  c_pos := hc
  y_nonneg := hy
  E_nonneg := hE
  M_nonneg := mul_nonneg (by positivity) hM
  A := fun u x => F.amplitude u (inputAngles d q₀ θ x)
  G := fun u x => ∑ i, F.gamma i u (inputAngles d q₀ θ x i)
  A_analytic := h.amplitude_analytic
  G_analytic := fun x hx u hu => Finset.analyticAt_fun_sum _ fun i _ => h.gamma_analytic i x hx u hu
  A_measurable := h.amplitude_measurable
  G_measurable := fun u hu => Finset.aestronglyMeasurable_fun_sum _ fun i _ => h.gamma_measurable i u hu
  amplitude := h.amplitude_bound
  log_deriv := fun x hx u hu => transfer_sum_deriv_bound
    (fun i => h.gamma_analytic i x hx) (fun i => h.first_derivative i x hx) hu
  attenuation := by
    intro x hx
    have hs := Finset.sum_le_sum (s:=Finset.univ) fun i _ => h.attenuation i x hx
    simpa only [←Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul, Complex.re_sum] using hs

theorem power_eq_aggregate {d : ℕ} {F : Factors d} {q₀ θ : ℝ} {z : ℂ} {ρ c E M : ℝ}
    (hρ : 0<ρ) (hc : 0<c) (hE : 0≤E) (hM : 0≤M) (hy : 0≤z.im)
    (h : DiskHypotheses F q₀ θ z ρ c E M) (ell : ℕ) (hl : ell≤d+1) (L : ℕ) :
    actualPower F ell hl q₀ θ L = (aggregate hρ hc hE hM hy h).coefficient ell hl L := by
  funext u
  unfold actualPower TransferDiskInput.coefficient
  congr 1
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro x
  unfold TransferDiskInput.density transferProduct
  dsimp [aggregate]
  rw [←Complex.exp_sum,←Complex.exp_nat_mul,Finset.sum_neg_distrib]
  congr 3
  ring

/-- Equation (3019–3021) with the same constants for all particles and
powers. All individual attenuations and logarithmic derivatives are inputs;
the displayed inequality and analyticity come from the actual Haar integral. -/
theorem transfer_power_derivative_estimate (ell j : ℕ) {C M ρ c : ℝ} (hC : 0<C)
    (hM : 0≤M) (hρ : 0<ρ) (hc : 0<c) :
    ∃ D>(0:ℝ), ∀ κ : ℝ, ∀ {d : ℕ}, 0<d → ∀ (F : Factors d) (q₀ θ : ℝ) (z : ℂ),
    |θ|≤Real.pi → 0≤z.im → DiskHypotheses F q₀ θ z ρ c (C^(d+1)*Real.exp (-κ*((d+1:ℕ):ℝ)^2)) M →
    ∀ (hl : ell≤d+1) (L : ℕ), 1≤L →
      AnalyticAt ℂ (actualPower F ell hl q₀ θ L) z ∧
      ‖iteratedDeriv j (actualPower F ell hl q₀ θ L) z‖ ≤
        D^(d+1)/((d+1).factorial:ℝ)*Real.exp (-κ*((d+1:ℕ):ℝ)^2)*
        (L:ℝ)^((j:ℝ)-transferExponent d ell)*
        Real.exp (-(c/2)*(L:ℝ)*(((d+1:ℕ):ℝ)*z.im+(Winding.windingDistance θ)^2/((d+1:ℕ):ℝ))) := by
  obtain ⟨D,hD,hb⟩ := quantitative_transfer_rate ell j hC hM hρ hc
  refine ⟨D,hD,?_⟩
  intro κ d hd F q₀ θ z hθ hy h hl L hL
  have hE : 0≤C^(d+1)*Real.exp (-κ*((d+1:ℕ):ℝ)^2) := by positivity
  let a := aggregate hρ hc hE hM hy h
  rw [power_eq_aggregate hρ hc hE hM hy h]
  exact ⟨a.coefficient_analytic ell hl L z (mem_ball_self hρ),
    hb κ hd a rfl rfl le_rfl le_rfl hl L hL hθ⟩

end
end LinIsing.UISDC.Transfer
