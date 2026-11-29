import IsingCommon.UISDCLocalPhysicalTaylor
import IsingCommon.UISDCLocalHolomorphicPole

/-! The original sharp location error on every zero-sum shape in the
fixed Euclidean ball. Its cubic, fourth, and squared-Q terms retain the
three different normalizations required by the subsequent period argument. -/
namespace LinIsing.UISDC.Negative
noncomputable section
open Set Filter Complex Metric
open scoped Topology BigOperators

def shapeRemainder {n : ℕ} (v : Fin n→ℂ) : ℝ :=
  (∑ i,‖v i‖^3)/(n:ℝ)+(∑ i,‖v i‖^4)+(displacementSquare n v)^2/(n:ℝ)

theorem physical_sharp_moving_pole {s : ℕ} {F : Family s} (hF : Admissible F) {η : Fin s→ℂ} (hη : η∈parameterSet F) :
    ∃ r>0, ∃ σ>0, ∃ L>0, ∃ C>0, ∀ᶠ n : ℕ in atTop,∃ T : complexPlane n→ℂ,
      AnalyticOnNhd ℂ T (shapeBall n σ) ∧ ∀ v∈shapeBall n σ,
        T v∈ball (tau n:ℂ) r ∧ windingField F η (v:Fin n→ℂ) (T v)=0 ∧
        deriv (windingField F η (v:Fin n→ℂ)) (T v)≠0 ∧ ‖T v-(tau n:ℂ)‖≤L*displacementSquare n v/(n:ℝ) ∧
        ‖T v-saddlePosition F η (v:Fin n→ℂ)‖≤(C/(n:ℝ))*shapeRemainder (v:Fin n→ℂ) ∧
        ∀ z∈closedBall (tau n:ℂ) r,windingField F η (v:Fin n→ℂ) z=0 → z=T v := by
  obtain ⟨r,hr,S,hS,L,hL,hP⟩ := physical_holomorphic_pole hF hη
  obtain ⟨R,hR,M,hM,hW⟩ := physical_weighted_taylor hF hη
  obtain ⟨c,hc,hsl⟩ := normal_slope_lower hF hη
  let σ := min S (min ((R/4)^2) (R/(4*L)))
  have hσ : 0<σ := lt_min hS (lt_min (by positivity) (by positivity))
  let C := M*(L^2+L+Real.pi+1)/c
  have hC : 0<C := by dsimp [C];positivity
  refine ⟨r,hr,σ,hσ,L,hL,C,hC,?_⟩
  have ht := IsingBulk.Anisotropic.NegativeDominance.tau_complex_tendsto_zero.eventually (ball_mem_nhds (0:ℂ) (show 0<R/4 by positivity))
  have hd := IsingBulk.Anisotropic.NegativeDominance.winding_angle_complex_tendsto_zero.eventually (ball_mem_nhds (0:ℂ) (show 0<R/4 by positivity))
  filter_upwards [hP,hW,hsl,ht,hd,eventually_ge_atTop (1:ℕ)] with n hP hB hnS ht hd hn
  obtain ⟨T,hA,hT⟩ := hP
  have hsub : shapeBall n σ ⊆ shapeBall n S := fun v hv => (show displacementSquare n v<σ from hv).trans_le (min_le_left _ _)
  refine ⟨T,hA.mono hsub,?_⟩
  intro v hv
  obtain ⟨hTr,hZ,hD,hU,hunique⟩ := hT v (hsub hv)
  refine ⟨hTr,(windingField_zero_iff (n:=n) F η (v:Fin n→ℂ) (T v) hn).mpr hZ,hD,hU,?_,hunique⟩
  let Q := displacementSquare n v
  have Qpos : 0≤Q := displacementSquare_nonneg n v
  have qsmall : Q<σ := hv
  have hQc := qsmall.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hQs := qsmall.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have ht' : ‖(tau n:ℂ)‖<R/4 := mem_ball_zero_iff.mp ht
  have hd' : ‖windingCenter n‖<R/4 := mem_ball_zero_iff.mp hd
  have hnr : 1≤(n:ℝ) := by exact_mod_cast hn
  have hTu := hU.trans (div_le_self (mul_nonneg hL.le Qpos) hnr)
  have hTnorm : ‖T v‖<R := by
    have hsum : ‖T v‖≤‖T v-(tau n:ℂ)‖+‖(tau n:ℂ)‖ := by simpa using norm_add_le (T v-(tau n:ℂ)) (tau n:ℂ)
    have h := (lt_div_iff₀ (by positivity : 0<4*L)).mp hQc
    dsimp only [Q] at h
    linarith
  have hball {x y : ℂ} (hx : ‖x‖<R) (hy : ‖y‖<R) : (x,y)∈ball ((0:ℂ),(0:ℂ)) R := by
    rwa [mem_ball,Prod.dist_eq,max_lt_iff,dist_zero_right,dist_zero_right, and_iff_right hx]
  have hind (i : Fin n) : ‖windingCenter n+(v:Fin n→ℂ) i‖<R := by
    have hi : ‖(v:Fin n→ℂ) i‖^2≤Q := Finset.single_le_sum (fun j (_:j∈Finset.univ) => sq_nonneg ‖(v:Fin n→ℂ) j‖) (Finset.mem_univ i)
    have hsi : ‖(v:Fin n→ℂ) i‖<R/4 := by nlinarith only [hQs,hi,hR,norm_nonneg ((v:Fin n→ℂ) i)]
    exact (norm_add_le _ _).trans_lt (by linarith)
  have hEst := hB (T v) (v:Fin n→ℂ) v.property (hball (by linarith) (by linarith))
    (hball hTnorm (by linarith)) (fun i => hball hTnorm (hind i)) hZ
  exact separate_phase_remainder hL.le Qpos (Finset.sum_nonneg (fun i _ => by positivity))
    (Finset.sum_nonneg (fun i _ => by positivity)) hM.le hc hnS (norm_nonneg _) (by exact_mod_cast hn : 0<(n:ℝ))
    (norm_nonneg _) hU hEst

end
end LinIsing.UISDC.Negative
