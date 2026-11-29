import IsingCommon.ISOAffineCollisionChart

/-! Identify the affine chart Jacobian and the complete localized
physical bulk integrand, including every particle factor and the one
integer winding of the constrained final angle. -/
namespace LinIsing.ISO
noncomputable section
open Set Filter Complex Metric MeasureTheory
open scoped Topology BigOperators

theorem affineCollisionHomotopy_smooth {m : ℕ} (q : ℝ) : ContDiff ℝ 2 (affineCollisionHomotopy (m:=m) q) := by
  apply contDiff_pi.mpr
  intro i
  have hc : ContDiff ℝ 2 ((↑):ℝ → ℂ) := Complex.ofRealCLM.contDiff
  have hi : ContDiff ℝ 2 (fun w : ParameterBox (m+1) => w i.succ) := by fun_prop
  have ht : ContDiff ℝ 2 (fun w : ParameterBox (m+1) => w 0) := by fun_prop
  exact (hc.comp hi).add ((hc.comp (ht.mul (hi.sub contDiff_const))).mul contDiff_const)

theorem affine_spatial_differential {m : ℕ} (q : ℝ) (w : ParameterBox (m+1)) (j : Fin m) :
    fderiv ℝ (affineCollisionHomotopy q) w (coordinateBasis j.succ)=Pi.single j (1+(w 0:ℂ)*I) := by
  let H := affineCollisionHomotopy (m:=m) q
  let h := coordinateBasis j.succ
  let P := fun t : ℝ => w+t•h
  have hline : H ∘ P=(fun t : ℝ => H w+t•(Pi.single j (1+(w 0:ℂ)*I) : Fin m → ℂ)) := by
    funext t i
    rcases eq_or_ne i j with e|e
    · subst i; simp [H,P,h,affineCollisionHomotopy,coordinateBasis,Pi.add_apply,Pi.smul_apply,Complex.real_smul]; ring
    · simp [H,P,h,affineCollisionHomotopy,coordinateBasis,Pi.add_apply,Pi.smul_apply,Pi.single_eq_of_ne e,Pi.single_eq_of_ne ((Fin.succ_injective _).ne e)]
  have hP : HasDerivAt P h 0 := by simpa [P] using (((hasDerivAt_id (0:ℝ)).smul_const h).const_add w)
  have he : w=P 0 := by simp [P]
  have hh := ((affineCollisionHomotopy_smooth (m:=m) q).differentiable (by norm_num) w).hasFDerivAt.comp_hasDerivAt_of_eq 0 hP he
  change HasDerivAt (H ∘ P) _ 0 at hh
  rw [hline] at hh
  have hR : HasDerivAt (fun t : ℝ => H w+t•(Pi.single j (1+(w 0:ℂ)*I) : Fin m → ℂ)) (Pi.single j (1+(w 0:ℂ)*I)) 0 := by
    simpa using (((hasDerivAt_id (0:ℝ)).smul_const (Pi.single j (1+(w 0:ℂ)*I) : Fin m → ℂ)).const_add (H w))
  exact hh.unique hR

theorem physical_collision_chart_jacobian {m : ℕ} {σ : Sign} {x q : ℝ} (hx : 0<x) (h₂ : x<2) (hc : isCollision σ x (m+1) q)
    {a : Fin m → ℝ} (ha : chartRadius q a<endpointAngle x-|q|) (v : ℝ) :
    originalGraphJacobian σ x v a=(1+(v:ℂ)*I)^m := by
  have he := exact_collision_homotopy_germ (w:=Fin.cons v a) hx h₂ hc (by simpa only [Fin.tail_cons] using ha)
  let L : ℂ := 1+(v:ℂ)*I
  have hM : (fun j i : Fin m => fderiv ℝ (profileHomotopy σ (periodicContourProfile x)) (Fin.cons v a) (coordinateBasis j.succ) i)=Matrix.diagonal (fun _ => L) := by
    ext j i
    rw [he.fderiv_eq,affine_spatial_differential]
    rcases eq_or_ne i j with h|h
    · subst i; simp [L]
    · simp [L,Pi.single_eq_of_ne h,Matrix.diagonal_apply_ne _ h.symm]
  change Matrix.det _=_
  rw [hM,Matrix.det_diagonal]; simp [L]

theorem complete_chart_section {m : ℕ} {σ : Sign} {x q : ℝ} (hx : 0<x) (h₂ : x<2)
    (hc : isCollision σ x (m+1) q) {k : ℤ} (hk : signAngle σ-((m+1:ℕ):ℝ)*q=(k:ℝ)*(2*Real.pi))
    {a : Fin m → ℝ} (ha : chartRadius q a<endpointAngle x-|q|) (v : ℝ) :
    complexSection σ (independentGraph σ x v a)=fun i => (q:ℂ)+(1+(v:ℂ)*I)*(independentAngles (a-centerVector m q) i:ℂ)+(lastWinding k i:ℂ)*(2*(Real.pi:ℂ)) := by
  rw [show complexSection σ (independentGraph σ x v a)=periodicConstrainedGraph σ x v a from (periodic_graph_in_section σ x v a).symm]
  have hmean : periodicCenter σ x a=q := collision_chart_mean hx h₂ hc ha
  funext i
  have hre : (constrainedAngles σ a i:ℂ)=(q:ℂ)+(independentAngles (a-centerVector m q) i:ℂ)+(lastWinding k i:ℂ)*(2*(Real.pi:ℂ)) := by
    exact_mod_cast raw_collision_coordinates hk a i
  simp only [periodicConstrainedGraph,hre,hmean,all_angles_on_inner_sheet hx h₂ hc ha]
  push_cast; ring

theorem physical_chart_density_germ {m : ℕ} {σ : Sign} {x q : ℝ} (hx : 0<x) (h₂ : x<2)
    (hc : isCollision σ x (m+1) q) (v : ℝ) :
    ∀ᶠ w : ℂ × (Fin m → ℝ) in 𝓝 0,
      haarFactor (m+1)*spatialVolume (sectionBulk σ ((x:ℂ)+w.1)) (profileHomotopy σ (periodicContourProfile x)) v (centerVector m q+w.2)=
        (planeVandermonde (realTangentMap w.2):ℂ)*chartB σ x q (1+(v:ℂ)*I) (w.1,complexTangent (independentAngles w.2))/
          chartD σ x q (1+(v:ℂ)*I) (w.1,complexTangent (independentAngles w.2)) := by
  let L : ℂ := 1+(v:ℂ)*I
  obtain ⟨k,hk⟩ := constrained_grid_winding hc.2.1
  have hc₀ : Continuous (fun w : ℂ × (Fin m → ℝ) => chartRadius q (centerVector m q+w.2)) :=
    (chartRadius_continuous q).comp (continuous_const.add continuous_snd)
  have hinner : chartRadius q (centerVector m q+(0 : ℂ × (Fin m → ℝ)).2)<endpointAngle x-|q| := by
    simpa only [Prod.snd_zero,add_zero,chartRadius_center] using sub_pos.mpr hc.1
  obtain ⟨hψ,hψπ,hcos⟩ := interior_phase hx h₂ hc.1
  let W := fun (w : ℂ × (Fin m → ℝ)) (i : Fin (m+1)) => (x:ℂ)+w.1-cos ((q:ℂ)+L*(independentAngles w.2 i:ℂ))
  have hW (i : Fin (m+1)) : Tendsto (fun w => W w i) (𝓝 0) (𝓝 (Real.cos (boundaryPhase x q):ℂ)) := by
    have hA : Continuous (fun w : ℂ × (Fin m → ℝ) => (independentAngles w.2 i:ℂ)) :=
      continuous_ofReal.comp ((continuous_apply i).comp ((independentAngles_continuous m).comp continuous_snd))
    have hcont : Continuous (fun w : ℂ × (Fin m → ℝ) => W w i) := by dsimp [W]; fun_prop (disch := assumption)
    have hzero : independentAngles (0 : Fin m → ℝ) i=0 := by
      change (realTangentMap (0 : Fin m → ℝ) : AnglesEuclidean (m+1)) i=0
      rw [show realTangentMap (0 : Fin m → ℝ)=0 from (realTangentLinearEquiv m).map_zero]; rfl
    have he : W 0 i=(Real.cos (boundaryPhase x q):ℂ) := by simp [W,hzero,hcos]
    exact he ▸ hcont.continuousAt
  have hroot (i : Fin (m+1)) := (hW i).eventually (sheetRoot_at_oscillator hψ hψπ)
  filter_upwards [hc₀.continuousAt (Iio_mem_nhds hinner),Filter.eventually_all.mpr hroot] with w hi hu
  let a := centerVector m q+w.2
  have hsub : a-centerVector m q=w.2 := by dsimp [a]; abel
  have hG := complete_chart_section hx h₂ hc hk hi v
  change complexSection σ (independentGraph σ x v a)=_ at hG
  rw [show centerVector m q+w.2=a by rfl,spatialVolume_eq_product,profileHomotopy_physical]
  change haarFactor (m+1)*(sectionBulk σ ((x:ℂ)+w.1) (independentGraph σ x v a)*originalGraphJacobian σ x v a)=_
  rw [physical_collision_chart_jacobian hx h₂ hc hi v,sectionBulk,hG,hsub,lifted_bulk_int_periods]
  have hR (i : Fin (m+1)) : transferAt ((x:ℂ)+w.1,(q:ℂ)+L*(independentAngles w.2 i:ℂ))=chartRoots x q L (w.1,complexTangent (independentAngles w.2)) i := hu i
  let u := chartRoots x q L (w.1,complexTangent (independentAngles w.2))
  let z := fun i => (q:ℂ)+L*complexTangent (independentAngles w.2) i
  change haarFactor (m+1)*(bulkDensity σ (fun i => transferAt ((x:ℂ)+w.1,z i)) z*L^m)=_
  have hU : (fun i => transferAt ((x:ℂ)+w.1,z i))=u := funext hR
  rw [hU,mul_comm (bulkDensity σ u z) _,←mul_assoc]
  have hd := constrained_density_factor σ (q:ℂ) L (complexTangent (independentAngles w.2)) u
  rw [physical_vandermonde_on_plane] at hd
  simpa only [Nat.add_sub_cancel] using! hd

end
end LinIsing.ISO
