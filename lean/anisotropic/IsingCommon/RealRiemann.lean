import IsingCommon.RealGridCells

/-! Varying integrands on Cartesian power grids. This includes the
zero-dimensional cube, and the particle diagonals are not omitted. -/
namespace LinIsing.UISDC.RealSpin.Mesh
noncomputable section
open MeasureTheory Filter Set Spin Curve
open scoped BigOperators Real Topology
variable {n d : ℕ} [NeZero n]

def average (n : ℕ) (f : (Fin d → ℝ) → ℝ) :=
  (∑ i : Fin d → Fin n, f (fun j => pAngle n (i j))) / ((n:ℝ)^d)
def integralMean (f : (Fin d → ℝ) → ℝ) := (∫ x in angularCube d,f x) / (2*π)^d

theorem grid_reindex (h : Even n) (f : (Fin d → ℝ) → ℝ) :
    (∑ i : Fin d → Fin n, f (fun j => pAngle n (i j))) =
      ∑ i : Fin d → Fin n, f (sample i) := by
  let e := Equiv.ofBijective (idxP h) (p_bij h)
  let a : (Fin d → Fin n) ≃ (Fin d → Fin n) :=
    { toFun := fun i j => e (i j)
      invFun := fun i j => e.symm (i j)
      left_inv := fun i => funext fun _ => e.symm_apply_apply _
      right_inv := fun i => funext fun _ => e.apply_symm_apply _ }
  rw [←Equiv.sum_comp a (fun i => f (sample i))]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  exact funext fun j => (p_eq h (i j)).symm

theorem block_error {f : (Fin d → ℝ) → ℝ} (hf : Continuous f)
    {i : Fin d → Fin n} {a ε : ℝ} (h : ∀ x ∈ block i, |a-f x| ≤ ε) :
    |(2*step n)^d * a - ∫ x in block i,f x| ≤ ε * (2*step n)^d := by
  have b := norm_setIntegral_le_of_norm_le_const (μ:=volume)
    (f:=fun x => a-f x) (C:=ε) (block_finite i)
    (fun x hx => by rw [Real.norm_eq_abs];exact h x hx)
  have k : IntegrableOn f (block i) :=
    (hf.continuousOn.integrableOn_compact (closed_compact d)).mono_set
      ((block_subset i).trans (cube_subset d))
  have k' : IntegrableOn (fun _ : Fin d → ℝ => a) (block i) := integrableOn_const (block_finite i).ne
  rw [integral_sub k' k,setIntegral_const,
    smul_eq_mul,block_measure,Real.norm_eq_abs] at b
  exact b

theorem block_mass (d n : ℕ) [NeZero n] :
    (n:ℝ)^d*(2*step n)^d = (2*π)^d := by rw [←mul_pow,mul_left_comm,step_mul]

theorem riemann_bound {f g : (Fin d → ℝ) → ℝ} (hf : Continuous f) (hn : Even n)
    {ε : ℝ} (h : ∀ i : Fin d → Fin n,∀ x ∈ block i, |g (sample i)-f x| ≤ ε) :
    |average n g - integralMean f| ≤ ε := by
  have a : |(2*step n)^d * (∑ i : Fin d → Fin n,g (sample i)) -
      ∫ x in angularCube d,f x| ≤ ε*(2*π)^d := by
    rw [integral_cells (n:=n) hf,Finset.mul_sum,←Finset.sum_sub_distrib]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply (Finset.sum_le_sum (fun i _ => block_error hf (h i))).trans
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,
      Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow,mul_left_comm,block_mass]
  have t : 0 < (2*π)^d := by positivity
  apply (mul_le_mul_iff_left₀ t).mp
  rw [←abs_of_pos t,←abs_mul,abs_of_pos t,sub_mul,average,grid_reindex hn,integralMean,
    div_mul_cancel₀ _ t.ne']
  rw [←block_mass d n,mul_comm ((n:ℝ)^d),←mul_assoc]
  have hn' := NeZero.pos n
  field_simp
  rw [←block_mass d n] at a
  convert a using 1 <;> ring

theorem varying_riemann {f : (Fin d → ℝ) → ℝ} (hf : Continuous f)
    {g : ℕ → (Fin d → ℝ) → ℝ}
    (hg : TendstoUniformlyOn g f atTop (closed d)) :
    Tendsto (fun w => average (len w) (g w)) atTop (𝓝 (integralMean f)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ,hδ,H⟩ := Metric.uniformContinuousOn_iff.mp
    ((closed_compact d).uniformContinuousOn_of_continuous hf.continuousOn)
    (ε/4) (by positivity)
  filter_upwards [len_step.eventually (gt_mem_nhds hδ),
    Metric.tendstoUniformlyOn_iff.mp hg (ε/4) (by positivity)] with w hw h
  rw [Real.dist_eq]
  apply lt_of_le_of_lt _ (show ε/2<ε by linarith)
  apply riemann_bound hf (len_even w)
  intro i z hz
  have a := H (sample i) (sample_mem i) z (cube_subset d (block_subset i hz)) ((block_dist hz).trans_lt hw)
  have b := h (sample i) (sample_mem i)
  rw [dist_comm] at b
  rw [←Real.dist_eq]
  exact (dist_triangle _ (f (sample i)) _).trans (by linarith)

end
end LinIsing.UISDC.RealSpin.Mesh
