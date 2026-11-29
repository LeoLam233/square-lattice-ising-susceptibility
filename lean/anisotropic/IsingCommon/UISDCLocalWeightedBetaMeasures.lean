import IsingCommon.UISDCLocalPhysicalRadialError
import IsingCommon.UISDCLocalTailExponential

/-! Exact central-angular and doubled-scale tail integrals on the
independent-coordinate plane, normalized by the positive physical period.
The cutoff is the actual dimension-dependent beta variable. -/
namespace LinIsing.UISDC.Negative
noncomputable section
open Set Filter Complex MeasureTheory
open IsingBulk.AnisoF002.NegativeHT.Angular
open scoped Topology BigOperators

def shapeX {d : ℕ} (a : ℝ) (v : constrainedPlane d) := betaRadialScale (d+1) a*‖v‖^2

def shapeTail (d : ℕ) (a c : ℝ) := {v : constrainedPlane d | c<shapeX a v}

theorem measurable_shape_tail (d : ℕ) (a c : ℝ) : MeasurableSet (shapeTail d a c) :=
  (isOpen_lt continuous_const (by unfold shapeX;fun_prop)).measurableSet

theorem kernel_shapeX {d : ℕ} (j : ℕ) (a : ℝ) (v : constrainedPlane d) :
    betaRealKernel d j a v=planeVandermonde v/(tau (d+1)*(1+shapeX a v))^(j+1) := by
  have ht : tau (d+1)≠0 := (IsingBulk.Anisotropic.NegativeDominance.tau_pos (d+1) (Nat.succ_pos _)).ne'
  have hN : ((d+1:ℕ):ℝ)≠0 := by positivity
  unfold betaRealKernel shapeX betaRadialScale
  congr 3
  field_simp

theorem half_shapeX {d : ℕ} (a : ℝ) (v : constrainedPlane d) : shapeX (a/2) v=shapeX a v/2 := by
  unfold shapeX betaRadialScale
  ring

theorem beta_real_kernel_nonneg {d : ℕ} (j : ℕ) {a : ℝ} (ha : 0<a) (v : constrainedPlane d) : 0≤betaRealKernel d j a v := by
  have ht : 0<tau (d+1) := IsingBulk.Anisotropic.NegativeDominance.tau_pos _ (Nat.succ_pos _)
  exact div_nonneg (planeVandermonde_nonneg _) (pow_nonneg (add_nonneg ht.le (mul_nonneg (div_nonneg ha.le (by positivity)) (sq_nonneg _))) _)

theorem beta_real_kernel_integrable {d : ℕ} (hd : 0<d) (j : ℕ) (hj : alpha (d+1)<(j:ℝ)+1) {a : ℝ} (ha : 0<a) :
    Integrable (betaRealKernel d j a) (independentMeasure d) := by
  obtain ⟨he,hp⟩ := positive_beta_real_mass hd j hj ha
  by_contra h
  exact hp.ne' (he.symm.trans (integral_undef h))

theorem positive_angular_mass {d : ℕ} (hd : 0<d) (j : ℕ) (hj : alpha (d+1)<(j:ℝ)+1) {a : ℝ} (ha : 0<a) (φ : AngularSphere d→ℝ) :
    (∫ v : constrainedPlane d,betaRealKernel d j a v*Fourth.angularLift φ v ∂independentMeasure d)=
      (physicalBetaPeriod d j (a:ℂ)).re*(∫ θ : AngularSphere d,φ θ ∂angularLaw d) := by
  obtain ⟨hR,h⟩ := physical_radial_angular_law hd j hj ha
  have hh := h (fun _ => 1) φ
  simp only [betaJointTest,mul_one,div_self hR.ne'] at hh
  exact (div_eq_iff (positive_beta_real_mass hd j hj ha).2.ne').mp hh |>.trans (mul_comm ..)

theorem scaled_kernel_cancellation (w t A B : ℝ) (hA : A≠0) (k : ℕ) :
    w/(t*A)^k*(A^k/B^k)=w/(t*B)^k := by
  calc _=w/(t*B)^k*(A^k/A^k) := by rw [mul_pow,mul_pow];ring
       _=_ := by rw [div_self (pow_ne_zero _ hA),mul_one]

theorem half_scale_tail_mass {d : ℕ} (hd : 0<d) (j : ℕ) (hj : alpha (d+1)<(j:ℝ)+1) {a c : ℝ} (ha : 0<a) (hc : 0≤c) :
    (∫ v in shapeTail d a c,betaRealKernel d j (a/2) v ∂independentMeasure d)/(physicalBetaPeriod d j (a:ℂ)).re=
      (∫ x in Ioi c,x^(alpha (d+1)-1)/(1+x/2)^(j+1))/(∫ x in Ioi (0:ℝ),betaRadialDensity (d+1) j x) := by
  let n := d+1
  let k := betaRadialScale n a
  let g := fun x : ℝ => if c<x then (1+x)^(j+1)/(1+x/2)^(j+1) else 0
  let L := fun x : ℝ => x^(alpha n-1)/(1+x/2)^(j+1)
  have hk : 0<k := beta_scale_pos (Nat.succ_pos _) ha
  obtain ⟨_,h⟩ := physical_radial_angular_law hd j hj ha
  let : IsProbabilityMeasure (angularLaw d) := angularLaw_isProbability hd
  have hh := h g (fun _ => 1)
  rw [show (∫ θ : AngularSphere d,(1:ℝ) ∂angularLaw d)=1 by simp,one_mul] at hh
  have hpt (v : constrainedPlane d) : betaRealKernel d j a v*g (shapeX a v)*Fourth.angularLift (fun _ => 1) v=
      (shapeTail d a c).indicator (betaRealKernel d j (a/2)) v := by
    let x := shapeX a v
    have hx : 0≤x := mul_nonneg hk.le (sq_nonneg _)
    by_cases hcx : c<x
    · have hv : v≠0 := by intro e;rw [show x=0 by simp [x,shapeX,e]] at hcx;exact hc.not_gt hcx
      have hm : v∈shapeTail d a c := hcx
      rw [indicator_of_mem hm,kernel_shapeX j a,kernel_shapeX j (a/2),half_shapeX]
      simp only [Fourth.angularLift,hv,dite_false,mul_one]
      change planeVandermonde v/(tau n*(1+x))^(j+1)*(if c<x then _ else 0)=_
      simp only [hcx,ite_true]
      have h₁ : 0<1+x := by positivity
      exact scaled_kernel_cancellation _ _ _ _ h₁.ne' _
    · have hm : v∉shapeTail d a c := hcx
      rw [indicator_of_notMem hm]
      simp only [g,show ¬c<shapeX a v from hcx,ite_false,mul_zero,zero_mul]
  have hX : betaJointTest d j a g (fun _ => 1)=∫ v in shapeTail d a c,betaRealKernel d j (a/2) v ∂independentMeasure d := by
    unfold betaJointTest
    change (∫ v : constrainedPlane d,betaRealKernel d j a v*g (shapeX a v)*Fourth.angularLift (fun _ => 1) v ∂independentMeasure d)=_
    simp_rw [hpt]
    exact integral_indicator (measurable_shape_tail d a c)
  have hptR (x : ℝ) (hx : x∈Ioi (0:ℝ)) : betaRadialDensity n j x*g x=(Ioi c).indicator L x := by
    by_cases he : c<x
    · rw [indicator_of_mem (show x∈Ioi c from he)]
      simp only [g,he,ite_true,betaRadialDensity,L]
      have hpos : 0<1+x := by have hx₀ : 0<x := hx;linarith
      calc _=x^(alpha n-1)/(1+x/2)^(j+1)*((1+x)^(j+1)/(1+x)^(j+1)) := by ring
           _=_ := by rw [div_self (pow_ne_zero _ hpos.ne'),mul_one]
    · simp only [g,he,ite_false,mul_zero,indicator_of_notMem (show x∉Ioi c from he)]
  have hI : (∫ x in Ioi (0:ℝ),betaRadialDensity n j x*g x)=∫ x in Ioi c,L x := by
    rw [setIntegral_congr_fun measurableSet_Ioi hptR,integral_indicator measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi,
      inter_eq_left.mpr (Ioi_subset_Ioi hc)]
  rw [hX,hI] at hh
  exact hh

theorem physical_half_scale_tail {d : ℕ} (hd : 2≤d) (ho : Odd (d+1)) {a c₀ : ℝ} (ha : 0<a)
    (j : ℕ) (hj : 0<j) (hε : ((d+1:ℕ):ℝ)^2/(j:ℝ)≤1/16) (hc : c₀≤((d+1:ℕ):ℝ)^2) :
    let n := d+1
    let ε := (n:ℝ)^2/(j:ℝ)
    Real.exp c₀*((∫ v in shapeTail d a (32*ε),betaRealKernel d j (a/2) v ∂independentMeasure d)/(physicalBetaPeriod d j (a:ℂ)).re)≤Real.exp (-(n:ℝ)^2) := by
  let n := d+1
  have hJ : 0<(j:ℝ) := by exact_mod_cast hj
  have hconv : alpha (d+1)<(j:ℝ)+1 := by
    have h := (div_le_iff₀ hJ).mp hε
    unfold alpha;linarith
  dsimp only
  rw [half_scale_tail_mass (by omega) j hconv ha (by positivity)]
  exact actual_beta_tail_small ho (by omega) hj hc hε

end
end LinIsing.UISDC.Negative
