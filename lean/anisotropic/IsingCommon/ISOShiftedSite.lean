import IsingCommon.ISOSiteGerm
import IsingCommon.ISOLogTransport
import IsingCommon.ISOGaussianMass

/-! At x+iy the physical site factors on the fixed deformed contour decay
as a shifted Gaussian. Across the full complex disk of radius H/(1+A)
they gain a constant independent of the distance A. -/
namespace LinIsing.ISO
noncomputable section
open Set Filter Complex Metric MeasureTheory
open scoped Topology BigOperators

theorem uniform_graph_velocity {a b : ℝ} (ha : 0<a) (hb : b<2) (v : ℝ) :
    ∃ J>0, ∀ x∈Icc a b, ∀ n : ℕ, ∀ r : Fin n → ℝ, ‖graphJacobian x v r‖≤J^n := by
  let f := fun x : ℝ => max ‖pieceX (outerProfileSlope x) v‖ ‖pieceX 1 v‖
  have hc : ContinuousOn f (Icc a b) := by
    intro x hx
    have hn : Real.pi-endpointAngle x≠0 := (sub_pos.mpr (endpointAngle_range (ha.trans_le hx.1) (hx.2.trans_lt hb)).2).ne'
    have he : ContinuousAt endpointAngle x := by unfold endpointAngle; fun_prop
    have hs : ContinuousAt outerProfileSlope x := he.neg.div (continuousAt_const.sub he) hn
    dsimp [f,pieceX]; fun_prop (disch := assumption)
  obtain ⟨J,hJ⟩ := isCompact_Icc.bddAbove_image hc
  refine ⟨max 1 J,zero_lt_one.trans_le (le_max_left _ _),?_⟩
  intro x hx n r
  exact (graphJacobian_bound x v r).trans <| pow_le_pow_left₀
    ((norm_nonneg _).trans (le_max_left _ _)) ((hJ ⟨x,hx,rfl⟩).trans (le_max_right _ _)) n

theorem site_gaussian_with_origin {a b : ℝ} (ha : 0<a) (hb : b<2) :
    ∃ ε>0, ∃ k>0, ∀ x∈Icc a b, ∀ A B : ℕ, B≤A → ∃ c∈Icc (-(Real.arccos (x/2))) 0,
      ∀ r∈angleWindow, ∀ v∈Icc 0 ε, ∀ y∈Icc 0 ε,
        ‖transferAt (energyHeight x y,deformedAngle x r c v)^A*anglePoint (deformedAngle x r c v)^B‖
          ≤Real.exp (-(k*v)*(A:ℝ)*(r-c)^2) := by
  obtain ⟨ε,hε,k,hk,hG⟩ := site_factor_Gaussian ha hb
  refine ⟨ε,hε,k,hk,?_⟩
  intro x hx A B hBA
  by_cases hA : A=0
  · subst A; have hB := Nat.eq_zero_of_le_zero hBA; subst B
    exact ⟨0,⟨neg_nonpos.mpr (Real.arccos_nonneg _),le_rfl⟩,by intros; simp⟩
  obtain ⟨c,hc,_,h⟩ := hG x hx A B (Nat.pos_of_ne_zero hA) hBA
  exact ⟨c,hc,fun r hr v hv y hy => h r (abs_le.mpr hr) v hv y hy⟩

theorem energy_segment_distance {x y : ℝ} (hy : 0≤y) (η q : ℂ) {t : ℝ} (ht : t∈Icc (0:ℝ) 1) :
    dist (energyHeight x y+(t:ℂ)*η,q) ((x:ℂ),q)≤y+‖η‖ := by
  rw [Prod.dist_eq,dist_self,max_eq_left (dist_nonneg)]
  calc
    _ ≤ dist (energyHeight x y+(t:ℂ)*η) (energyHeight x y)+dist (energyHeight x y) (x:ℂ) := dist_triangle _ _ _
    _ = t*‖η‖+y := by
      rw [dist_eq_norm,add_sub_cancel_left,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht.1,
        ←energyHeight_zero x,dist_energyHeight,sub_zero,abs_of_nonneg hy]
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right ht.2 (norm_nonneg η)]

theorem perturbed_site_weight {A B : ℕ} {E η q : ℂ} {M H g : ℝ} (hM : 0≤M)
    (hη : ‖η‖≤H/(1+(A:ℝ)))
    (hpath : ∀ t∈Icc (0:ℝ) 1, (E+(t:ℂ)*η,q)∈transferDomain ∧ ‖transferLogDerivative (E+(t:ℂ)*η,q)‖≤M)
    (hbase : ‖transferAt (E,q)^A*anglePoint q^B‖ ≤ g) :
    ‖transferAt (E+η,q)^A*anglePoint q^B‖ ≤ Real.exp (M*H)*g := by
  have h := relative_transfer_bound hpath
  have hs : (A:ℝ)*‖η‖≤H := by
    have hh := (le_div_iff₀ (by positivity : 0<1+(A:ℝ))).mp hη
    nlinarith only [hh,norm_nonneg η]
  have he : (Real.exp (M*‖η‖))^A ≤ Real.exp (M*H) := by
    rw [←Real.exp_nat_mul,Real.exp_le_exp]
    calc _ = M*((A:ℝ)*‖η‖) := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_left hs hM
  calc
    _ = ‖transferAt (E+η,q)‖^A*‖anglePoint q^B‖ := by rw [norm_mul,norm_pow]
    _ ≤ (Real.exp (M*‖η‖)*‖transferAt (E,q)‖)^A*‖anglePoint q^B‖ :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) h A) (norm_nonneg _)
    _ = (Real.exp (M*‖η‖))^A*‖transferAt (E,q)^A*anglePoint q^B‖ := by simp only [mul_pow,norm_mul,norm_pow]; ring
    _ ≤ _ := mul_le_mul he hbase (norm_nonneg _) (Real.exp_pos _).le

end
end LinIsing.ISO
