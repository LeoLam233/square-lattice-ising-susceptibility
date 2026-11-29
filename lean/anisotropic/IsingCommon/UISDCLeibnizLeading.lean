import IsingCommon.UISDCEdgeLowerScale
import IsingCommon.UISDCPhysicalUpperObstruction

/-! The original unsquared physical prefactor acts on the true scaled
derivative by multiplication by its boundary value. -/
namespace LinIsing.UISDC.Noncollinear
noncomputable section
open Set Filter Complex Negative Targets
open scoped Topology BigOperators
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

theorem scaled_leibniz {b : ℝ} {f U : ℂ→ℂ} (k : ℕ) (v : ℝ) (L : ℂ)
    (hU : AnalyticAt ℂ U (b:ℂ))
    (hf : ∀ᶠ e : ℝ in 𝓝[>] 0,AnalyticAt ℂ f ((b:ℂ)+(e:ℂ)*I))
    (H : ∀ j≤k,Tendsto (fun e : ℝ=>((e:ℂ)*I)^(v:ℂ)*iteratedDeriv j f ((b:ℂ)+(e:ℂ)*I))
      (𝓝[>] 0) (𝓝 (if j=k then L else 0))) :
    Tendsto (fun e : ℝ=>((e:ℂ)*I)^(v:ℂ)*iteratedDeriv k (U*f) ((b:ℂ)+(e:ℂ)*I))
      (𝓝[>] 0) (𝓝 (U b*L)) := by
  let z:=fun e : ℝ=>(b:ℂ)+(e:ℂ)*I
  let w:=fun e : ℝ=>((e:ℂ)*I)^(v:ℂ)
  have T (i) (hi : i∈Finset.range (k+1)) : Tendsto
      (fun e : ℝ=>(k.choose i:ℂ)*iteratedDeriv i U (z e)*(w e*iteratedDeriv (k-i) f (z e)))
      (𝓝[>] 0) (𝓝 (if i=0 then U b*L else 0)) := by
    have hc : ContinuousAt (iteratedDeriv i U) (b:ℂ) := by
      simpa only [iteratedDeriv_eq_iterate] using (hU.iterated_deriv i).continuousAt
    have h:=((hc.tendsto.comp (physical_ray_tendsto b)).const_mul (k.choose i:ℂ)).mul (H (k-i) (Nat.sub_le _ _))
    by_cases he : i=0
    · subst i
      simpa [z,w] using h
    · have hlt : k-i≠k:=by have hh:=Finset.mem_range.mp hi;omega
      simpa [z,w,he,hlt] using h
  have S:=tendsto_finsetSum _ T
  have SS : (∑ i∈Finset.range (k+1),if i=0 then U b*L else 0)=U b*L := by simp
  rw [SS] at S
  apply S.congr'
  filter_upwards [hf,(physical_ray_tendsto b).eventually hU.eventually_analyticAt] with e hF hV
  rw [iteratedDeriv_mul (hV.contDiffAt (n:=k)) hF.contDiffAt,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  dsimp only [z,w]
  ring

end
end LinIsing.UISDC.Noncollinear
