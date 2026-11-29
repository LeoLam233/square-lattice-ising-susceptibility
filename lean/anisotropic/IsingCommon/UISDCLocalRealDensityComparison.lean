import IsingCommon.UISDCLocalMovingDensity
import IsingCommon.UISDCLocalTwoWindings
import IsingCommon.UISDCLocalPointwisePoleError

/-! Source 2381–2405 and 2473–2490, with the actual positive pole of
the first physical winding and the physical quadratic beta integrand. -/
namespace LinIsing.UISDC.Negative
noncomputable section
open Set Filter Complex Metric
open IsingBulk.AnisoF002.NegativeHT.Angular
open scoped Topology BigOperators

theorem physical_kernel_position {s d : ℕ} (F : Family s) (η : Fin s→ℂ) (v : constrainedPlane d) (j : ℕ) :
    physicalBetaKernel d j (modelH F η (d+1)) v=(planeVandermonde v:ℂ)/(saddlePosition F η (complexify v:Fin (d+1)→ℂ))^(j+1) := by
  unfold physicalBetaKernel saddlePosition
  rw [(complexify_square v).1]
  congr 3
  ring

theorem real_density_error {s : ℕ} {F : Family s} (hF : Admissible F) {η : Fin s→ℂ} (hη : η∈parameterSet F) :
    ∃ σ>0,∃ C>0,∃ K>0,∀ᶠ d : ℕ in atTop,Odd (d+1) → ∃ T : complexPlane (d+1)→ℂ,
      AnalyticOnNhd ℂ T (shapeBall (d+1) σ) ∧ ∀ v : constrainedPlane d, ‖v‖^2<σ →
      let n := d+1
      let w := complexify v
      let t := T w
      let t₀ := saddlePosition F η (w:Fin n→ℂ)
      let D := positiveDen F η v
      let a := (modelH F η n).re
      let ρ := residueConstant F η n
      let E := residueLog F η t (w:Fin n→ℂ)
      windingField F η (w:Fin n→ℂ) t=0 ∧ windingDerivative F η t (w:Fin n→ℂ)≠0 ∧
      ‖t-t₀‖≤C/(n:ℝ)*shapeRemainder (w:Fin n→ℂ) ∧ 0<D ∧ D≤‖t₀‖ ∧ ‖t-t₀‖≤D/4 ∧
      tau n+a*‖v‖^2/(4*(n:ℝ))≤t.re ∧ 0<t.re ∧ ‖E‖≤K*(n:ℝ)*‖v‖^2 ∧
      ∀ j : ℕ,windingDensity F η j (windingCenter n) T v=ρ*(planeVandermonde v:ℂ)*exp E/t^(j+1) ∧
       ‖windingDensity F η j (windingCenter n) T v-ρ*physicalBetaKernel d j (modelH F η n) v‖ ≤
       ‖ρ‖*planeVandermonde v*((Real.exp (K*(n:ℝ)*‖v‖^2+2*((j+1:ℕ):ℝ)*‖t-t₀‖/D)-1)/D^(j+1)) := by
  obtain ⟨_,_,S,hS,L,hL,C,hC,K,hK,hT⟩ := physical_moving_density hF hη
  obtain ⟨r,hr,S',hS',hSep⟩ := real_pole_separation hF hη
  let σ := min S (min S' (r/L))
  have hσ : 0<σ := lt_min hS (lt_min hS' (div_pos hr hL))
  refine ⟨σ,hσ,C,hC,K,hK,?_⟩
  have hsucc : Tendsto (fun d : ℕ => d+1) atTop atTop := tendsto_add_atTop_nat 1
  filter_upwards [hsucc.eventually hT,hSep,hsucc.eventually (hessian_real_bounds hF)] with d hT hT' hH
  intro ho
  let n := d+1
  obtain ⟨T,hA,hT⟩ := hT ho
  obtain ⟨T',_,hS₀⟩ := hT'
  have subS : shapeBall n σ ⊆ shapeBall n S := fun v hv => (show displacementSquare n v<σ from hv).trans_le (min_le_left _ _)
  refine ⟨T,hA.mono subS,?_⟩
  intro v hv
  let w := complexify v
  let t := T w
  let t₀ := saddlePosition F η (w:Fin n→ℂ)
  let D := positiveDen F η v
  let ρ := residueConstant F η n
  let E := residueLog F η t (w:Fin n→ℂ)
  have hQ : displacementSquare n w=‖v‖^2 := (complexify_square v).2
  have hQ' : w∈shapeBall n σ := by change displacementSquare n w<σ;rwa [hQ]
  obtain ⟨_,hZ,hD,hU,hR,_,hraw,hE,_⟩ := hT w (subS hQ')
  rw [hQ] at hE hU
  obtain ⟨_,_,_,_,hm,hq,hRe,hpos,hun⟩ := hS₀ v (hv.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  have hnear : T w∈closedBall (tau n:ℂ) r := by
    rw [mem_closedBall,dist_eq_norm]
    have hn : 1≤(n:ℝ) := by exact_mod_cast Nat.succ_pos d
    have hh := (lt_div_iff₀ hL).mp (hv.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
    exact hU.trans ((div_le_self (mul_nonneg hL.le (sq_nonneg _)) hn).trans (by linarith))
  have hroot : T w=T' w := hun _ hnear hZ
  change ‖T' w-t₀‖≤D/4 at hq
  change _≤(T' w).re at hRe
  change 0<(T' w).re at hpos
  rw [←hroot] at hq hRe hpos
  have hDpos : 0<D := by
    have ha : 0<(modelH F η n).re := lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) (hH η hη).1
    have hτ : 0<tau n := IsingBulk.Anisotropic.NegativeDominance.tau_pos n (Nat.succ_pos _)
    dsimp only [D,positiveDen]
    positivity
  refine ⟨hZ,hD,hR,hDpos,hm,hq,hRe,hpos,hE,?_⟩
  intro j
  have hfull : windingDensity F η j (windingCenter n) T v=ρ*(planeVandermonde v:ℂ)*exp E/t^(j+1) := by
    change ((-2)*edgeWeight _ _ _ _ _/windingDerivative F η t (w:Fin n→ℂ))/t^(j+1)=_
    have hx : edgeVandermonde (fun i => windingCenter n+(w:Fin n→ℂ) i)=(planeVandermonde v:ℂ) := physical_vandermonde v _
    calc _=(ρ*edgeVandermonde (fun i => windingCenter n+(w:Fin n→ℂ) i)*exp E)/t^(j+1) := congrArg (fun z => z/t^(j+1)) hraw
         _=_ := by rw [hx]
  refine ⟨hfull,?_⟩
  rw [hfull,physical_kernel_position]
  change ‖ρ*(planeVandermonde v:ℂ)*exp E/t^(j+1)-ρ*((planeVandermonde v:ℂ)/t₀^(j+1))‖≤_
  have he : ρ*(planeVandermonde v:ℂ)*exp E/t^(j+1)-ρ*((planeVandermonde v:ℂ)/t₀^(j+1))=
      ρ*(planeVandermonde v:ℂ)*(exp E/t^(j+1)-1/t₀^(j+1)) := by ring
  rw [he,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (planeVandermonde_nonneg v)]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (norm_nonneg _) (planeVandermonde_nonneg v))
  apply (complete_pole_integrand_error (j+1) E t t₀ D hDpos hm hq).trans
  gcongr

end
end LinIsing.UISDC.Negative
