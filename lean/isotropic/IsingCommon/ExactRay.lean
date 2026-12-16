import IsingCommon.ExactFull
import IsingCommon.ISOCutoffJetSplit
import IsingCommon.ExactSurface

/-! Proposition 6, ray estimates. Here the even remainder has the
stronger finite-limit property, before weakening to the printed bound. -/
namespace LinIsing.ISO.Sharp
noncomputable section
open Complex Filter Set MeasureTheory Metric Asymptotics
open BoundaryJets.Appendix BoundaryJets.RadialContinuation
open IsingBulk.AnisoF002.NegativeHT.Angular
open LinIsing.UISDC.Radial.Chart
open scoped BigOperators Topology Real
variable {n m : ℕ} {x q : ℝ} {σ : Sign}
set_option maxHeartbeats 1000000
variable {p : Phase} {j N : ℕ}
set_option backward.isDefEq.respectTransparency false

variable {ε : ℝ}

theorem ray_odd_limit (hx : 0<x) (hx' : x<2) (hn : leastResonantOrder p σ x n)
    (hno : NoEndpoint p σ x) (ho : Odd n) (hε : 0<ε) :
    ∃ L : ℂ,Tendsto (fun t : ℝ=>iteratedDeriv (criticalOrder n) (fullEnergy p σ) (ray x ε t) +
      ((criticalOrder n).factorial:ℂ) * (amplitude σ x n:ℂ) * (Real.log (1/t):ℂ))
        (𝓝[>] 0) (𝓝 L) := by
  obtain ⟨u,hu⟩ := leading_jet hx hx' hn hno
  let L := 1+(ε:ℂ)*I
  have hL : L≠0 := by intro e;have := congrArg Complex.re e;simp [L] at this
  let C := ((criticalOrder n).factorial:ℂ) * (amplitude σ x n:ℂ)
  refine ⟨u+C*Complex.log (L^2),((hu.comp (tilted_offset_germ hε)).add_const
    (C*Complex.log (L^2))).congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with t ht
  dsimp only [Function.comp_def,ray,leading,jetUnit,phase,C,L]
  rw [ite_eq_left ho,ite_eq_left ho,Complex.log_mul_ofReal _ ht _ (pow_ne_zero 2 hL),
    one_div,Real.log_inv,ofReal_neg]
  ring

theorem ray_even_limit (hx : 0<x) (hx' : x<2) (hn : leastResonantOrder p σ x n)
    (hno : NoEndpoint p σ x) (he : Even n) (hε : 0<ε) :
    ∃ L : ℂ,Tendsto (fun t : ℝ=>iteratedDeriv (criticalOrder n) (fullEnergy p σ) (ray x ε t) +
      I*((criticalOrder n).factorial:ℂ)*(1+(ε:ℂ)*I)⁻¹ * (amplitude σ x n:ℂ) *
        ((t^(-(1/2):ℝ):ℝ):ℂ)) (𝓝[>] 0) (𝓝 L) := by
  obtain ⟨u,hu⟩ := leading_jet hx hx' hn hno
  have hL : 0<(1+(ε:ℂ)*I).re := by simp
  have hL' : 1+(ε:ℂ)*I≠0 := by intro e;rw [e,zero_re] at hL;exact lt_irrefl _ hL
  have hsq : ((1+(ε:ℂ)*I)^2)^(1/2:ℂ)=1+(ε:ℂ)*I := by
    rw [one_div,Complex.sq_cpow_two_inv hL]
  have ho := Nat.not_odd_iff_even.mpr he
  refine ⟨u,(hu.comp (tilted_offset_germ hε)).congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with t ht
  have ht' : 0<t := ht
  dsimp only [Function.comp_def,ray,leading,jetUnit,phase]
  rw [ite_eq_right ho,ite_eq_right ho,half_cpow_positive_real (pow_ne_zero 2 hL') ht',hsq,
    Real.rpow_neg ht'.le,←Real.sqrt_eq_rpow,ofReal_inv]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem degree_log_bound :
    (fun _ : ℝ=>(1:ℝ)) =O[𝓝[>] (0:ℝ)] (fun t=>Real.log (Real.exp 1/t)) := by
  apply IsBigO.of_bound 1
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
  rw [one_mul,Real.norm_eq_abs,abs_one,Real.norm_eq_abs,
    Real.log_div (Real.exp_pos _).ne' ht.1.ne',Real.log_exp]
  exact le_trans (by linarith [Real.log_neg ht.1 ht.2] : (1:ℝ)≤1-Real.log t) (le_abs_self _)

theorem proposition6 (hx : 0<x) (hx' : x<2) (hn : leastResonantOrder p σ x n)
    (hno : NoEndpoint p σ x) :
    0<amplitude σ x n ∧
    (∀ j<criticalOrder n, ∃ L : ℂ,Tendsto
      (fun z=>iteratedDeriv j (fullEnergy p σ) ((x:ℂ)+z)) (𝓝[openUpper] 0) (𝓝 L)) ∧
    ∀ ε : ℝ,0<ε →
    (Odd n → (fun t : ℝ=>iteratedDeriv (criticalOrder n) (fullEnergy p σ) (ray x ε t) +
      ((criticalOrder n).factorial:ℂ) * (amplitude σ x n:ℂ) * (Real.log (1/t):ℂ))
      =O[𝓝[>] 0] (fun _=>(1:ℝ))) ∧
    (Even n → (fun t : ℝ=>iteratedDeriv (criticalOrder n) (fullEnergy p σ) (ray x ε t) +
      I*((criticalOrder n).factorial:ℂ)*(1+(ε:ℂ)*I)⁻¹ * (amplitude σ x n:ℂ) *
        ((t^(-(1/2):ℝ):ℝ):ℂ)) =O[𝓝[>] 0] (fun t=>Real.log (Real.exp 1/t))) := by
  refine ⟨top_positive hx hx' hn,fun _ hj=>lower_jet hx hx' hn hno hj,?_⟩
  intro ε hε
  constructor
  · intro ho
    exact (ray_odd_limit hx hx' hn hno ho hε).choose_spec.isBigO_one ℝ
  · intro he
    exact ((ray_even_limit hx hx' hn hno he hε).choose_spec.isBigO_one ℝ).trans degree_log_bound

end
end LinIsing.ISO.Sharp

