import IsingCommon.UISDCLocalFourthRadialMeasure
import IsingCommon.UISDCLocalFourthHomogeneity

/-! Explicit integration of the three unit-interval monomials gives
the radial denominator dim(H0)+degree(div F) in the true ball flux identity. -/
namespace LinIsing.UISDC.Fourth
noncomputable section
open MeasureTheory Set Metric Filter IsingBulk.AnisoF002.NegativeHT.Angular
open scoped BigOperators

def radialLeft (e : ℕ) (r : Ioi (0:ℝ)) : ℝ := max (1-r.val^2) 0 ^ 2 * r.val^e

def radialRight (e : ℕ) (r : Ioi (0:ℝ)) : ℝ := 4*max (1-r.val^2) 0 * r.val^(e+2)

theorem radialLeft_poly (e : ℕ) (r : Ioi (0:ℝ)) :
    radialLeft e r=unitRadialPower e r-2*unitRadialPower (e+2) r+unitRadialPower (e+4) r := by
  by_cases hr : r.val<1
  · have h : 0≤1-r.val^2 := by nlinarith [mul_self_le_mul_self r.property.le hr.le]
    simp only [radialLeft,unitRadialPower,hr,ite_true,max_eq_left h,pow_add]
    ring
  · have h : 1-r.val^2≤0 := by nlinarith [mul_self_le_mul_self (by norm_num : (0:ℝ)≤1) (le_of_not_gt hr)]
    simp [radialLeft,unitRadialPower,hr,max_eq_right h]

theorem radialRight_poly (e : ℕ) (r : Ioi (0:ℝ)) :
    radialRight e r=4*(unitRadialPower (e+2) r-unitRadialPower (e+4) r) := by
  by_cases hr : r.val<1
  · have h : 0≤1-r.val^2 := by nlinarith [mul_self_le_mul_self r.property.le hr.le]
    simp only [radialRight,unitRadialPower,hr,ite_true,max_eq_left h,pow_add]
    ring
  · have h : 1-r.val^2≤0 := by nlinarith [mul_self_le_mul_self (by norm_num : (0:ℝ)≤1) (le_of_not_gt hr)]
    simp [radialRight,unitRadialPower,hr,max_eq_right h]

theorem radialLeft_value (t e : ℕ) :
    (∫ r,radialLeft e r ∂Measure.volumeIoiPow t)=
    8/(((t:ℝ)+e+1)*(t+e+3)*(t+e+5)) := by
  simp_rw [radialLeft_poly]
  have hsub : Integrable (fun r => unitRadialPower e r-2*unitRadialPower (e+2) r) (Measure.volumeIoiPow t) :=
    (unitRadialPower_int t e).sub ((unitRadialPower_int t (e+2)).const_mul 2)
  rw [integral_add hsub
    (unitRadialPower_int t (e+4)),integral_sub (unitRadialPower_int t e)
    ((unitRadialPower_int t (e+2)).const_mul 2),integral_const_mul]
  simp only [unitRadialPower_integral,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one]
  field_simp
  ring

theorem radialRight_value (t e : ℕ) :
    (∫ r,radialRight e r ∂Measure.volumeIoiPow t)=8/(((t:ℝ)+e+3)*(t+e+5)) := by
  simp_rw [radialRight_poly]
  rw [integral_const_mul,integral_sub (unitRadialPower_int t (e+2)) (unitRadialPower_int t (e+4))]
  simp only [unitRadialPower_integral,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one]
  field_simp
  ring

theorem radial_denominator (t e : ℕ) :
    (∫ r,radialRight e r ∂Measure.volumeIoiPow t)=((t:ℝ)+e+1)*(∫ r,radialLeft e r ∂Measure.volumeIoiPow t) := by
  rw [radialRight_value,radialLeft_value]
  field_simp

theorem radialLeft_positive (t e : ℕ) : 0<∫ r,radialLeft e r ∂Measure.volumeIoiPow t := by
  rw [radialLeft_value]
  positivity

theorem norm_radius {d : ℕ} (r : Ioi (0:ℝ)) (θ : AngularSphere d) : ‖r.val • θ.val‖=r.val := by
  rw [norm_smul,Real.norm_of_nonneg r.property.le,show ‖θ.val‖=1 by simp,mul_one]

theorem moment_surface_flux {d : ℕ} (hd : 0<d) (q : ℕ) :
    (∫ θ : AngularSphere d,divergence (momentField q) θ.val ∂angularSurface d)=
    ((d:ℝ)+divDegree d q)*(∫ θ : AngularSphere d,inner ℝ θ.val (momentField q θ.val) ∂angularSurface d) := by
  let e := divDegree d q
  let t := d-1
  have hshape : (t:ℝ)+e+1=(d:ℝ)+e := by
    have hd' : 1≤d := hd
    dsimp [t]
    rw [Nat.cast_sub hd',Nat.cast_one]
    ring
  have h := unit_ball_weighted_divergence (smooth_momentField d q (k:=1))
  rw [separated_integral hd _ (fun θ => divergence (momentField q) θ.val) (radialLeft e) (by
    intro θ r
    simp only [ballCutoff,positiveSquare,norm_radius,moment_divergence_homogeneous q r.property,radialLeft,e]
    ring),
    separated_integral hd _ (fun θ => inner ℝ θ.val (momentField q θ.val)) (radialRight e) (by
    intro θ r
    simp only [ballFactor,norm_radius,moment_flux_homogeneous,radialRight,e]
    ring)] at h
  rw [radial_denominator,show ((d-1:ℕ):ℝ)+e+1=(d:ℝ)+e from hshape] at h
  apply mul_right_cancel₀ (radialLeft_positive (d-1) e).ne'
  convert h using 1
  ring

theorem ball_divergence_radial {d : ℕ} (hd : 0<d) (q : ℕ) :
    (∫ x in ball (0:constrainedPlane d) 1,divergence (momentField q) x ∂independentMeasure d)=
      (∫ θ : AngularSphere d,divergence (momentField q) θ.val ∂angularSurface d)/((d:ℝ)+divDegree d q) := by
  rw [←integral_indicator measurableSet_ball]
  rw [separated_integral hd _ (fun θ => divergence (momentField q) θ.val) (unitRadialPower (divDegree d q)) (by
    intro θ r
    have hm : r.val • θ.val∈ball (0:constrainedPlane d) 1 ↔ r.val<1 := by
      rw [Metric.mem_ball,dist_zero_right,norm_radius]
    by_cases hr : r.val<1
    · rw [Set.indicator_of_mem (hm.mpr hr)]
      simp [unitRadialPower,hr,moment_divergence_homogeneous q r.property,mul_comm]
    · rw [Set.indicator_of_notMem (fun h => hr (hm.mp h))]
      simp [unitRadialPower,hr])]
  rw [unitRadialPower_integral]
  rw [Nat.cast_add,Nat.cast_add,Nat.cast_sub (by omega : 1≤d),Nat.cast_one]
  rw [show (d:ℝ)-1+divDegree d q+1=(d:ℝ)+divDegree d q by ring]
  ring

theorem moment_unit_ball_flux {d : ℕ} (hd : 0<d) (q : ℕ) :
    (∫ x in ball (0:constrainedPlane d) 1,divergence (momentField q) x ∂independentMeasure d)=
      ∫ θ : AngularSphere d,inner ℝ θ.val (momentField q θ.val) ∂angularSurface d := by
  rw [ball_divergence_radial hd q,moment_surface_flux hd q]
  have h : (d:ℝ)+divDegree d q≠0 := by positivity
  field_simp

end
end LinIsing.UISDC.Fourth
