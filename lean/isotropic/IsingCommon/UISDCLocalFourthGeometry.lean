import IsingCommon.UISDCLocalA4PolarMeasure

/-! Cubic and quartic powers on the actual zero-total-momentum
Euclidean sphere, as in 2407–2421. -/
namespace LinIsing.UISDC.Fourth
noncomputable section
open Set Filter MeasureTheory IsingBulk.AnisoF002.NegativeHT.Angular
open scoped BigOperators

def P4 {d : ℕ} (x : constrainedPlane d) : ℝ := ∑ i : Fin (d+1), (x:Ambient d) i^4

def W {d : ℕ} (θ : AngularSphere d) : ℝ := ((d+1:ℕ):ℝ)*P4 θ.val

theorem quadratic_sphere {d : ℕ} (θ : AngularSphere d) : (∑ i, (θ.val:Ambient d) i^2)=1 := by
  rw [←constrained_norm_sq]
  have hn : ‖θ.val‖=1 := by simp
  rw [hn,one_pow]

theorem W_nonneg {d : ℕ} (θ : AngularSphere d) : 0≤W θ := by
  unfold W P4
  positivity

theorem scaled_fourth_eq {d : ℕ} (θ : AngularSphere d) (r : ℝ) :
    (∑ i, (r*(θ.val:Ambient d) i)^4) = r^4*W θ/((d+1:ℕ):ℝ) := by
  simp only [mul_pow,←Finset.mul_sum,W,P4]
  field_simp

theorem scaled_cubic_le {d : ℕ} (θ : AngularSphere d) (r : ℝ) :
    (∑ i, |r*(θ.val:Ambient d) i|^3)≤|r|^3*Real.sqrt (W θ/((d+1:ℕ):ℝ)) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i => |(θ.val:Ambient d) i|) (fun i => (θ.val:Ambient d) i^2)
  have he (x : ℝ) : |x| * x^2=|x|^3 := by rw [←sq_abs];ring
  simp only [he,sq_abs,←pow_mul,Nat.reduceMul,quadratic_sphere,one_mul] at hcs
  have hp : P4 θ.val=W θ/((d+1:ℕ):ℝ) := by unfold W;field_simp
  have hh : (∑ i, |(θ.val:Ambient d) i|^3)≤Real.sqrt (P4 θ.val) :=
    Real.le_sqrt_of_sq_le hcs
  simp only [abs_mul,mul_pow,←Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (hp ▸ hh) (by positivity)

theorem quartic_le_one {d : ℕ} (θ : AngularSphere d) : P4 θ.val≤1 := by
  have hcoord (i : Fin (d+1)) : (θ.val:Ambient d) i^2≤1 := by
    rw [←quadratic_sphere θ]
    exact Finset.single_le_sum (fun j _ => sq_nonneg ((θ.val:Ambient d) j)) (Finset.mem_univ i)
  rw [←quadratic_sphere θ]
  unfold P4
  apply Finset.sum_le_sum
  intro i _
  have h := mul_le_mul_of_nonneg_left (hcoord i) (sq_nonneg ((θ.val:Ambient d) i))
  nlinarith


theorem W_le_particles {d : ℕ} (θ : AngularSphere d) : W θ≤((d+1:ℕ):ℝ) := by
  simpa only [W,mul_one] using mul_le_mul_of_nonneg_left (quartic_le_one θ) (by positivity : (0:ℝ)≤((d+1:ℕ):ℝ))

end
end LinIsing.UISDC.Fourth
