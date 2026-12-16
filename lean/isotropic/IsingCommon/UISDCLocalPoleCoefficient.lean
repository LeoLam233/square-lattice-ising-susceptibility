import IsingCommon.UISDCLocalSimplePole

/-! True Taylor coefficient of a single isolated pole on the positively
oriented Cauchy circle about zero. This produces the source's minus sign. -/
namespace LinIsing.UISDC.Negative
noncomputable section
open Set Filter Complex Metric
open scoped Topology Interval

theorem pole_derivative (T R : ℂ) (j : ℕ) :
    ∀ z : ℂ,z≠T →
    iteratedDeriv j (fun w : ℂ => R/(w-T)) z=(-1:ℂ)^j*(j.factorial:ℂ)*R/(z-T)^(j+1) := by
  induction j with
  | zero => intro z _;simp [iteratedDeriv_zero]
  | succ j ih =>
    intro z hz
    let a := (-1:ℂ)^j*(j.factorial:ℂ)*R
    have he : iteratedDeriv j (fun w : ℂ => R/(w-T)) =ᶠ[𝓝 z] (fun w => a/(w-T)^(j+1)) :=
      (eventually_ne_nhds hz).mono (fun w hw => ih w hw)
    have hq := (hasDerivAt_const z a).div (((hasDerivAt_id z).sub_const T).pow (j+1)) (pow_ne_zero _ (sub_ne_zero.mpr hz))
    rw [iteratedDeriv_succ,he.deriv_eq]
    apply hq.deriv.trans
    dsimp only [a,id,Pi.pow_apply]
    simp only [zero_mul,zero_sub,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel,mul_one]
    rw [pow_succ (-1:ℂ) j,pow_succ (z-T) (j+1)]
    have hzt : z-T≠0 := sub_ne_zero.mpr hz
    rw [pow_succ (z-T) j]
    field_simp [hzt]

theorem pole_taylor_coefficient (R : ℂ) {T : ℂ} (hT : T≠0) (j : ℕ) :
    iteratedDeriv j (fun z : ℂ => R/(z-T)) 0/(j.factorial:ℂ)= -R/T^(j+1) := by
  rw [pole_derivative T R j 0 hT.symm,zero_sub,neg_eq_neg_one_mul T,mul_pow,pow_succ (-1:ℂ) j]
  have hfac : (j.factorial:ℂ)≠0 := by exact_mod_cast j.factorial_ne_zero
  field_simp [hfac,hT]

theorem oriented_pole_coefficient (R : ℂ) {T : ℂ} {r : ℝ} (hr : 0<r) (hT : r<‖T‖) (j : ℕ) :
    ((2*(Real.pi:ℂ)*I)⁻¹)*(∮ z in C(0,r),(1/z^(j+1))*(R/(z-T)))= -R/T^(j+1) := by
  have hT₀ : T≠0 := norm_pos_iff.mp (hr.trans hT)
  have ha : DifferentiableOn ℂ (fun z : ℂ => R/(z-T)) (closedBall 0 r) := by
    intro z hz
    have hn : z≠T := by intro he;subst z;rw [mem_closedBall_zero_iff] at hz;exact (not_lt_of_ge hz) hT
    exact ((hasDerivAt_const z R).div ((hasDerivAt_id z).sub_const T) (sub_ne_zero.mpr hn)).differentiableAt.differentiableWithinAt
  have hc := (ha.diffContOnCl_ball subset_rfl).circleIntegral_one_div_sub_center_pow_smul hr j
  simp only [sub_zero,smul_eq_mul] at hc
  rw [hc,←pole_taylor_coefficient R hT₀ j]
  have hpi : 2*(Real.pi:ℂ)*I≠0 := by exact Complex.two_pi_I_ne_zero
  field_simp [hpi]

end
end LinIsing.UISDC.Negative
