import IsingCommon.UISDCRowAbsorption

/-! Return from the two determinants to the manuscript pair product.
The subquadratic row-norm loss is absorbed into the Gaussian before the
square root is taken. -/
noncomputable section
namespace LinIsing.UISDC.Cluster
open Set Filter
open scoped Topology BigOperators

def ordinaryPairProduct {n : ℕ} (z u : Fin n → ℂ) : ℂ :=
  ManuscriptCauchy.unordered (fun i j => rootKernel (z i) (z j)*rootKernel (u i) (u j))

theorem ordinary_pair_square {n : ℕ} (z u : Fin n → ℂ)
    (hz : ∀ i j,1-z i*z j≠0) (hu : ∀ i j,1-u i*u j≠0) :
    ‖ordinaryPairProduct z u‖^2=‖completeRootProduct z‖*‖completeRootProduct u‖ := by
  rw [norm_complete_det z hz,norm_complete_det u hu]
  have he (v : Fin n → ℂ) (hv : ∀ i j,1-v i*v j≠0) :
      (Matrix.of (fun i j => 1+rootKernel (v i) (v j))).det=
        ManuscriptCauchy.unordered (fun i j => rootKernel (v i) (v j)^2) :=
    ManuscriptCauchy.kernel_cauchy v hv
  rw [he z hz,he u hu]
  simp only [ordinaryPairProduct,ManuscriptCauchy.unordered,norm_prod,norm_mul,
    Finset.prod_mul_distrib,norm_pow,mul_pow,Finset.prod_pow]

theorem absorb_row_gaussian {κ C : ℝ} (hκ : 0<κ) (hC : 0<C) :
    ∃ D>0,∀ n : ℕ,(Real.sqrt (n:ℝ))^n*C^n*Real.exp (-κ*(n:ℝ)^2)≤
      D^n*Real.exp (-(κ/2)*(n:ℝ)^2) := by
  let d := |Real.log κ|+Real.log C
  refine ⟨Real.exp d,Real.exp_pos _,?_⟩
  intro n
  by_cases hn : n=0
  · subst n
    simp
  have hn' : 0<(n:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hs : 0<Real.sqrt (n:ℝ) := Real.sqrt_pos.mpr hn'
  have hr := Real.log_le_sub_one_of_pos (mul_pos hκ hn')
  rw [Real.log_mul hκ.ne' hn'.ne'] at hr
  have hlog : Real.log (n:ℝ)≤κ*(n:ℝ)+2*|Real.log κ| := by
    linarith [abs_nonneg (Real.log κ),neg_abs_le (Real.log κ)]
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_mul (by positivity) (Real.exp_ne_zero _),Real.log_mul (pow_ne_zero _ hs.ne') (pow_ne_zero _ hC.ne'),
    Real.log_pow,Real.log_pow,Real.log_sqrt hn'.le,Real.log_exp,
    Real.log_mul (pow_ne_zero _ (Real.exp_ne_zero _)) (Real.exp_ne_zero _),Real.log_pow,Real.log_exp,Real.log_exp]
  dsimp only [d]
  nlinarith [mul_le_mul_of_nonneg_left hlog hn'.le]

theorem ordinary_complete_gaussian {M δ : ℝ} (hM : 0≤M) (hδ : 0<δ) :
    ∃ A>0,∃ κ>0,∀ n : ℕ,∀ z u : Fin n → ℂ,
      (∀ i,‖u i‖≤M) → (∀ i j,δ≤‖1-u i*u j‖) → (∀ i j,1-z i*z j≠0) →
      (∀ i j,i≠j→ ‖rootKernel (z i) (z j)*rootKernel (u i) (u j)‖≤M) →
      ‖ordinaryPairProduct z u‖≤ A^n*Real.exp (-κ*(n:ℝ)^2) := by
  obtain ⟨A,hA,κ,hκ,hdel⟩ := deleted_root_gaussian hM hδ
  let C := 1+2*M/δ+M
  have hC : 0<C := by dsimp [C];positivity
  obtain ⟨D,hD,habs⟩ := absorb_row_gaussian hκ (mul_pos hC hA)
  refine ⟨Real.sqrt D,Real.sqrt_pos.mpr hD,κ/4,by positivity,?_⟩
  intro n z u hu hd hz hp
  have hbound := angular_row_absorption z u hM hδ hu hd hz hp (fun E hE he => hdel n u E hE he hu hd)
  rw [←ordinary_pair_square z u hz (fun i j => norm_pos_iff.mp (hδ.trans_le (hd i j)))] at hbound
  have hstep : ‖ordinaryPairProduct z u‖^2≤D^n*Real.exp (-(κ/2)*(n:ℝ)^2) := by
    apply hbound.trans
    change (Real.sqrt (n:ℝ))^n*C^n*(A^n*Real.exp _ )≤_
    rw [←mul_assoc,mul_assoc ((Real.sqrt (n:ℝ))^n) (C^n),←mul_pow]
    exact habs n
  have he : (Real.sqrt D^n*Real.exp (-(κ/4)*(n:ℝ)^2))^2=D^n*Real.exp (-(κ/2)*(n:ℝ)^2) := by
    rw [mul_pow,←pow_mul,pow_mul',Real.sq_sqrt hD.le,←Real.exp_nat_mul]
    norm_num
    ring_nf
    simp
  rw [←he] at hstep
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hstep

/-- Removable limits of the ordinary expression inherit the estimate,
including coincident angular/root coordinates. -/
theorem gaussian_to_removable {X : Type*} {l : Filter X} [l.NeBot] {F : X→ℂ} {P : ℂ} {B : ℝ}
    (hp : Tendsto F l (𝓝 P)) (hb : ∀ᶠ x in l,‖F x‖≤B) : ‖P‖≤B :=
  le_of_tendsto hp.norm hb

end LinIsing.UISDC.Cluster
