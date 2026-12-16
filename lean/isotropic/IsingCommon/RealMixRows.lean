import IsingCommon.RealMixInterpolation

/-! Multiplication of the real mixing matrix with the two Cauchy
blocks. Reflection cancels the odd summands exactly. -/
namespace LinIsing.UISDC.RealSpin.Curve.Fan
noncomputable section
open External Spin
open scoped BigOperators
variable {m n : ℕ} [NeZero m] [NeZero n] {q : Phase} {x y : ℝ} (u : Fan m n)

def summand (x y θ φ : ℝ) (b : Bool) (ψ : ℝ) :=
  u.amp x y θ * u.amp x y ψ * endFactor x y b ψ / pole (rad x y θ) (rad x y ψ) *
    (rad x y ψ - rad x y φ)⁻¹

def skew (x y θ ψ : ℝ) :=
  u.amp x y θ * u.amp x y ψ * (s θ*c ψ - c θ*s ψ) / pole (rad x y θ) (rad x y ψ)

theorem summand_neg (x y θ φ : ℝ) (b : Bool) (ψ : ℝ) :
    u.summand x y θ φ b (-ψ) = u.summand x y θ φ b ψ := by
  simp only [summand,u.amplitude_neg,rad_neg,endFactor_neg]

theorem ra_mem (x y : ℝ) (j : Fin n) : ∃ k, rad x y (u.φ j) = u.ry x y k := by
  obtain ⟨k,rfl⟩ := u.e.surjective j
  cases k with
  | inl k => exact ⟨k,rfl⟩
  | inr k =>
    refine ⟨k,?_⟩
    rw [u.anti,rad_neg]
    rfl

theorem even_sum (h : realPhase q x y) (θ : ℝ) (b : Bool) (j : Fin n) :
    ∑ i,halfBasis b (u.θ i)^2 * u.summand x y θ (u.φ j) b (u.θ i) =
      endSign b * (ell y / endRad x y b) * endFactor x y (!b) θ *
        (pole (rad x y θ) (rad x y (u.φ j)))⁻¹ := by
  rw [u.side_sum b _ (u.summand_neg _ _ _ _ _)]
  obtain ⟨k,e⟩ := u.ra_mem x y j
  rw [e,pole,←u.mix_half_sum h]
  apply Finset.sum_congr rfl
  intro i _
  rw [summand,e,rx]
  ring

theorem pair_cross (x y θ φ ψ : ℝ) :
    -u.skew x y θ ψ * dReal n x y ψ φ = -kappa n x y *
      (s θ * J x y φ * (s ψ*c ψ*u.summand x y θ φ true ψ) +
       s θ * F x y φ * (halfBasis false ψ ^ 2 * u.summand x y θ φ false ψ) -
       c θ * J x y φ * (halfBasis true ψ ^ 2 * u.summand x y θ φ true ψ) -
       c θ * F x y φ * (s ψ*c ψ*u.summand x y θ φ false ψ)) := by
  simp only [skew,dReal,F,J,summand,endFactor,endRad,halfBasis,f,g,div_eq_mul_inv]
  ring

theorem mixing_sum (h : realPhase q x y) (θ : ℝ) (j : Fin n) :
    ∑ i, -u.skew x y θ (u.θ i) * dReal n x y (u.θ i) (u.φ j) = cReal n x y θ (u.φ j) := by
  simp only [pair_cross,←Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_add_distrib]
  rw [u.odd_sum _ (u.summand_neg _ _ _ _ _),u.odd_sum _ (u.summand_neg _ _ _ _ _),
    u.even_sum h,u.even_sum h]
  simp only [cReal,F,J,g,f,endFactor,endRad,endSign,Bool.not_true,Bool.not_false,div_eq_mul_inv]
  ring

end
end LinIsing.UISDC.RealSpin.Curve.Fan
