import IsingCommon.UISDCEqualProofDiagonalCenters
import IsingCommon.UISDCEqualProofRadialObstruction

/-! UISDC 2013–2065. The two actual equal-angle collisions of a
primitive root, including the reflected signed negative chart, have
the same nonzero complex amplitude. -/
namespace LinIsing.UISDC.Radial.Diagonal
noncomputable section
open Set Filter Complex Metric Asymptotics ISO EqualRatio Arithmetic Chart
open IsingManuscript.UISDC
open scoped Topology BigOperators ComplexConjugate
set_option maxHeartbeats 1300000

theorem diagonal_real_nonzero {d : ℕ} {θ : ℝ} (hd : 5≤d) (hd6 : d≠6) (hζ : IsPrimitiveRoot (unitAngle θ) d) :
    Real.cos θ≠0 := by
  intro h
  apply (admissible_trace_not_small hd hd6 hζ).2.2.1
  rw [unitAngle_trace,h,ofReal_zero,mul_zero]

theorem first_number_ge (high : Bool) {d : ℕ} (hd : 5≤d) : 5≤firstNumber high d := by
  cases high
  · exact hd.trans (Nat.le_of_dvd (Nat.lcm_pos (by omega) (by decide)) (Nat.dvd_lcm_left _ _))
  · exact hd

theorem diagonal_phase_parity (high : Bool) {d : ℕ} (ho : high=true→Odd d) :
    firstNumber high d%2=1 ↔ high=true := by
  cases high
  · have hn : Even (Nat.lcm d 2):=even_iff_two_dvd.mpr (Nat.dvd_lcm_right _ _)
    simp [firstNumber,Nat.even_iff.mp hn]
  · exact Iff.intro (fun _ => rfl) (fun _ => Nat.odd_iff.mp (ho rfl))

theorem diagonal_curvature_nonzero {x α : ℝ} (hx : x≠0) (hα : α∈Ioo 0 Real.pi) : x*(1-(Real.cos α)^2)≠0 := by
  apply mul_ne_zero hx
  have ⟨hl,hr⟩:=strict_cos_bounds hα.1 hα.2
  have H:=mul_pos (sub_pos.mpr hr) (by linarith : 0<1+Real.cos α)
  nlinarith

theorem chart_amplitude_ne_zero {n : ℕ} (hn : 0<n) {θ X : ℝ} (hs : 0<Real.sin θ) (hX : X≠0) :
    energyChartAmplitude n θ X ≠0 := by
  have hnr : 0<(n:ℝ):=by exact_mod_cast hn
  have hg:=Real.Gamma_pos_of_pos (critical_exponent_positive hn)
  have hf : 0<Negative.factorialProduct n:=by apply Finset.prod_pos;intro i _;positivity
  have hden : (-I*(X:ℂ))^(Negative.alpha n:ℂ)≠0:=cpow_ne_zero_iff.mpr
    (Or.inl (mul_ne_zero (neg_ne_zero.mpr I_ne_zero) (ofReal_ne_zero.mpr hX)))
  have hI : (I^(n^2))⁻¹≠0:=inv_ne_zero (pow_ne_zero _ I_ne_zero)
  unfold energyChartAmplitude
  apply div_ne_zero
  · apply_rules [hI,mul_ne_zero,pow_ne_zero,neg_ne_zero.mpr one_ne_zero,I_ne_zero,
      ofReal_ne_zero.mpr hg.ne',ofReal_ne_zero.mpr hf.ne',
      ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hnr _).ne',ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hs _).ne']
  · exact mul_ne_zero (ofReal_ne_zero.mpr (Real.rpow_pos_of_pos Real.pi_pos _).ne') hden

def diagonalPositiveAmplitude (n : ℕ) (x θ : ℝ) := 2*energyChartAmplitude n θ (x*(1-(Real.cos θ)^2))

def diagonalAmplitude (n : ℕ) (x θ : ℝ) :=
  if 0<x then diagonalPositiveAmplitude n x θ else (-1:ℂ)^n*conj (diagonalPositiveAmplitude n (-x) (Real.pi-θ))

theorem diagonal_amplitude_ne_zero {n : ℕ} (hn : 0<n) {x θ : ℝ} (hx : x≠0) (hθ : θ∈Ioo 0 Real.pi) :
    diagonalAmplitude n x θ≠0 := by
  have NN {y a : ℝ} (h : y≠0) (ha : a∈Ioo 0 Real.pi) : diagonalPositiveAmplitude n y a≠0:=
    mul_ne_zero (by norm_num) (chart_amplitude_ne_zero hn (Real.sin_pos_of_pos_of_lt_pi ha.1 ha.2)
      (diagonal_curvature_nonzero h ha))
  unfold diagonalAmplitude
  split
  · exact NN hx hθ
  · exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) ((map_ne_zero (starRingEnd ℂ)).mpr
      (NN (neg_ne_zero.mpr hx) ⟨sub_pos.mpr hθ.2,sub_lt_self _ hθ.1⟩))

theorem diagonal_reflected_endpoint {d N : ℕ} {θ q : ℝ} (hd : 5≤d) (hd6 : d≠6)
    (hζ : IsPrimitiveRoot (unitAngle θ) d) (hN : 0<N)
    (hq : onGrid (momentumCharacter (reflectedMomentum N false)) N q) :
    -(2*Real.cos θ)≠1+Real.cos q := by
  have H:=(diagonal_no_endpoint hd hd6 hζ hN ((diagonal_signed_reflection N q).mp hq)).2
  rw [Real.cos_pi_sub] at H
  exact fun he => H (by linarith)

theorem physical_diagonal_particle {d : ℕ} {θ : ℝ} (high : Bool) (hd : 5≤d) (hd6 : d≠6)
    (hζ : IsPrimitiveRoot (unitAngle θ) d) (hθ : θ∈Ioo 0 Real.pi) :
    let n:=firstNumber high d
    let k:=radialDerivativeOrder n
    let ν:=(k:ℝ)+1-Negative.alpha n
    let x:=2*Real.cos θ
    let L:=diagonalAmplitude n x θ
    let F:=fun z => particleCoefficient .plus n (energyOnRadius x (unitAngle θ) z)
    L≠0 ∧ radialRemainder (fun t : ℝ => iteratedDeriv k F (t:ℂ)-L/(t^ν:ℝ)) (radialWeight ν) ∧
    ∀ j<k,radialRemainder (fun t : ℝ => iteratedDeriv j F (t:ℂ)) (fun t => if ν=1 ∧ j+1=k then 1+|Real.log t| else (1:ℝ)) := by
  intro n k ν x L F
  have hn : 5≤n:=first_number_ge high hd
  let m:=n-1
  have hm : 0<m:=by dsimp [m];omega
  have hn' : n=m+1:=by dsimp [m];omega
  have hc:=diagonal_real_nonzero hd hd6 hζ
  have hx : x≠0:=mul_ne_zero (by norm_num) hc
  have hs:=Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  have hh:=strict_cos_bounds hθ.1 hθ.2
  have hx' : -2<x ∧ x<2:=by dsimp [x];constructor <;> linarith [hh.1,hh.2]
  refine ⟨diagonal_amplitude_ne_zero (by omega) hx hθ,?_⟩
  rcases lt_or_gt_of_ne hx with hn₀|hp
  · let neg:=reflectedMomentum n false
    let α:=Real.pi-θ
    have hα : α∈Ioo 0 Real.pi:=⟨sub_pos.mpr hθ.2,sub_lt_self _ hθ.1⟩
    have hαs : 0<Real.sin α:=by simpa [α] using hs
    have hαe : -x=2*Real.cos α:=by simp only [α,x,Real.cos_pi_sub];ring
    have hC (q) : isCollision (momentumCharacter neg) (-x) (m+1) q ↔ q=α ∨ q= -α:=by
      rw [←hn'];exact diagonal_reflected_centers high hd hd6 hζ hθ (by dsimp [x] at hn₀;linarith) q
    have H:=actual_particle_center_sum hm (momentumCharacter neg) (neg_pos.mpr hn₀) (by linarith [hx'.1]) hαs
      (fun q hq => diagonal_reflected_endpoint hd hd6 hζ (Nat.succ_pos m) (by change onGrid (momentumCharacter (reflectedMomentum (m+1) false)) (m+1) q;rw [←hn'];change onGrid (momentumCharacter neg) (m+1) q at hq;rw [←hn'] at hq;exact hq))
    dsimp only at H
    rw [two_complex_constants (neg_pos.mpr hn₀) (by linarith [hx'.1]) hα.1 hαe hC,←hn'] at H
    have hj:=reflected_radial_jets (x:=x) hs n false
    constructor
    · apply (conjugate_bound ((-1:ℂ)^n) H.1).congr' _ EventuallyEq.rfl
      filter_upwards [hj] with t ht
      let G:=fun z => particleCoefficient (momentumCharacter neg) n (energyOnRadius (-x) (unitAngle α) z)
      have hleft : iteratedDeriv k F (t:ℂ)=(-1:ℂ)^n*conj (iteratedDeriv k G (t:ℂ)):=ht k
      change (-1:ℂ)^n*conj (iteratedDeriv k G (t:ℂ)-2*energyChartAmplitude n α (-x*(1-(Real.cos α)^2))/(t^ν:ℝ))=_
      rw [hleft]
      simp only [map_sub,map_div₀,conj_ofReal,L,diagonalAmplitude,ite_eq_right (not_lt.mpr hn₀.le),diagonalPositiveAmplitude,α]
      ring
    · intro j hj'
      exact (conjugate_bound ((-1:ℂ)^n) (H.2 j hj')).congr' (hj.mono (fun t ht => (ht j).symm)) EventuallyEq.rfl
  · have hC (q) : isCollision .plus x (m+1) q ↔ q=θ ∨ q= -θ:=by
      rw [←hn'];exact reduced_diagonal_centers high hd hd6 hζ hθ (by dsimp [x] at hp;linarith) q
    have H:=actual_particle_center_sum hm .plus hp hx'.2 hs (fun q hq => (diagonal_no_endpoint hd hd6 hζ (Nat.succ_pos m) hq).1)
    dsimp only at H
    rw [two_complex_constants hp hx'.2 hθ.1 rfl hC,←hn'] at H
    rw [show radialWeight ν=(fun t : ℝ => if ν=1 then 1+|Real.log t| else 1) from rfl]
    simpa only [L,diagonalAmplitude,ite_eq_left hp,diagonalPositiveAmplitude,F,k,ν,energyOnRadius,unitAngle,radialRemainder] using H

end
end LinIsing.UISDC.Radial.Diagonal
