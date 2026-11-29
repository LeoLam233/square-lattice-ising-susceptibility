import IsingCommon.ISOSiteDiskDensity

/-! Integrate the actual deformed N-particle density on the Cauchy
disk, with its Gaussian mass, Haar normalization and particle factorial. -/
namespace LinIsing.ISO
noncomputable section
open Set Filter Complex Metric MeasureTheory
open scoped Topology BigOperators

theorem graph_gaussian_integral {n A B : ℕ} {x c v : ℝ} {E : ℂ} {D L k : ℝ} (hD : 0≤D)
    (hmass : (∫ r in angularCube n,∏ i, Real.exp (-k*(A:ℝ)*(r i-c)^2))≤(L*(1+(A:ℝ))^(-(1/2:ℝ)))^n)
    (hpt : ∀ r∈angularCube n, ‖graphJacobian x v r *siteLiftDensity A B (E,graphAngles x c v r)‖
      ≤(D*(n:ℝ)^(3/4:ℝ))^n * ∏ i, Real.exp (-k*(A:ℝ)*(r i-c)^2)) :
    ‖siteGraphCoefficient n A B x c v E‖
      ≤ (D*L/(2*Real.pi))^n * (n:ℝ)^(3*(n:ℝ)/4)/(n.factorial:ℝ)*(1+(A:ℝ))^(-(n:ℝ)/2) := by
  let P := (D*(n:ℝ)^(3/4:ℝ))^n
  let g := fun r : Fin n → ℝ => ∏ i, Real.exp (-k*(A:ℝ)*(r i-c)^2)
  have hP : 0≤P := by dsimp [P]; positivity
  have hct : Continuous (fun r => P*g r) := by dsimp [g]; fun_prop
  have hIg : IntegrableOn (fun r => P*g r) (angularCube n) volume := hct.continuousOn.integrableOn_compact (cube_compact n)
  have hInt := norm_integral_le_of_norm_le hIg
    (ae_restrict_of_forall_mem (cube_compact n).measurableSet hpt)
  change ‖graphCubature x c v (fun q : Fin n → ℂ => siteLiftDensity A B (E,q))‖ ≤ ∫ r in angularCube n,P*g r at hInt
  rw [integral_const_mul] at hInt
  have hpre : ‖((n.factorial:ℂ)*(2*(Real.pi:ℂ))^n)⁻¹‖=((n.factorial:ℝ)*(2*Real.pi)^n)⁻¹ := by
    rw [norm_inv,norm_mul,norm_pow,norm_mul,Complex.norm_natCast,Complex.norm_ofNat,Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos]
  rw [siteGraphCoefficient,norm_mul,hpre]
  have hf : (n.factorial:ℝ)≠0 := by exact_mod_cast n.factorial_ne_zero
  apply (mul_le_mul_of_nonneg_left (hInt.trans (mul_le_mul_of_nonneg_left hmass hP)) (by positivity)).trans
  apply le_of_eq
  have hN : (n:ℝ)^(3*(n:ℝ)/4)=((n:ℝ)^(3/4:ℝ))^n := by
    rw [←Real.rpow_mul_natCast (Nat.cast_nonneg _)]; congr 1; ring
  have hA : (1+(A:ℝ))^(-(n:ℝ)/2)=((1+(A:ℝ))^(-(1/2:ℝ)))^n := by
    rw [←Real.rpow_mul_natCast (by positivity : 0≤1+(A:ℝ))]; congr 1; ring
  rw [hN,hA]; dsimp [P]; simp only [mul_pow,div_pow]; field_simp [hf,Real.pi_ne_zero]

theorem physical_site_disk_bound {a b : ℝ} (ha : 0<a) (hb : b<2) :
    ∃ v>0, ∃ H>0, ∃ D>0, ∀ x∈Icc a b, ∀ A B : ℕ, B≤A →
      ∃ c∈Icc (-(Real.arccos (x/2))) 0, ∀ n : ℕ,
        AnalyticOnNhd ℂ (siteGraphCoefficient n A B x c v) (ball (x:ℂ) (3*H)) ∧
        (∀ j : ℕ, ∀ y∈Icc 0 H, siteJetValue n A B j x y (iteratedDeriv j (siteGraphCoefficient n A B x c v) (energyHeight x y))) ∧
        ∀ y∈Icc 0 H, ∀ η : ℂ, ‖η‖≤H/(1+(A:ℝ)) →
          ‖siteGraphCoefficient n A B x c v (energyHeight x y+η)‖
            ≤D^n*(n:ℝ)^(3*(n:ℝ)/4)/(n.factorial:ℝ)*(1+(A:ℝ))^(-(n:ℝ)/2) := by
  obtain ⟨v,hv,H,hH,k,hk,D,hD,h⟩ := physical_site_disk_density ha hb
  obtain ⟨L,hL,hM⟩ := gaussian_cube hk
  refine ⟨v,hv,H,hH,D*L/(2*Real.pi),by positivity,?_⟩
  intro x hx A B hBA
  obtain ⟨c,hc,hC⟩ := h x hx A B hBA
  refine ⟨c,hc,?_⟩
  intro n
  obtain ⟨ha',ht,hpt⟩ := hC n
  exact ⟨ha',ht,fun y hy η hη => graph_gaussian_integral hD.le (hM A n c) (hpt y hy η hη)⟩

end
end LinIsing.ISO
