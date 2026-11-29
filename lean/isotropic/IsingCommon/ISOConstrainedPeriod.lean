import IsingCommon.ISORegularGraph
import Mathlib.Topology.Instances.AddCircle.Real

/-! Attach the compact signed cube to the actual N−1 independent Haar
coordinates. The last signed angle may cross the period seam; the original
piecewise profile descends continuously to the circle before forming the
mean and the constraint-preserving graph. -/
namespace LinIsing.ISO
noncomputable section
open Set Filter Complex Metric
open scoped Topology BigOperators

def principalAngle (r : ℝ) : ℝ := toIocMod Real.two_pi_pos (-Real.pi) r
def periodicContourProfile (x r : ℝ) : ℝ := contourProfile x (principalAngle r)

theorem principalAngle_window (r : ℝ) : principalAngle r∈Ioc (-Real.pi) Real.pi := by
  convert! toIocMod_mem_Ioc Real.two_pi_pos (-Real.pi) r using 2; ring

theorem principalAngle_shift (r : ℝ) : ∃ k : ℤ, r=principalAngle r+(k:ℝ)*(2*Real.pi) :=
  ⟨toIocDiv Real.two_pi_pos (-Real.pi) r,by rw [←zsmul_eq_mul]; exact (toIocMod_add_toIocDiv_zsmul Real.two_pi_pos (-Real.pi) r).symm⟩

theorem anglePoint_period_int (z : ℂ) (k : ℤ) :
    anglePoint (z+(k:ℂ)*(2*(Real.pi:ℂ)))=anglePoint z := by
  rw [anglePoint,anglePoint,add_mul,Complex.exp_add,mul_assoc (k:ℂ),Complex.exp_int_mul_two_pi_mul_I,mul_one]

theorem principalAngle_character (r : ℝ) : anglePoint (principalAngle r:ℂ)=anglePoint (r:ℂ) := by
  obtain ⟨k,hk⟩ := principalAngle_shift r
  have he : (r:ℂ)=(principalAngle r:ℂ)+(k:ℂ)*(2*(Real.pi:ℂ)) := by exact_mod_cast hk
  exact (anglePoint_period_int (principalAngle r:ℂ) k).symm.trans (congrArg anglePoint he.symm)

theorem periodic_profile (x : ℝ) : Function.Periodic (periodicContourProfile x) (2*Real.pi) := by
  intro r
  exact congrArg (contourProfile x) (toIocMod_periodic Real.two_pi_pos (-Real.pi) r)

theorem periodic_profile_continuous {x : ℝ} (hx : 0<x) (h₂ : x<2) : Continuous (periodicContourProfile x) := by
  let p := 2*Real.pi
  let _ : Fact (0<p) := ⟨Real.two_pi_pos⟩
  have hp : -Real.pi+p=Real.pi := by dsimp [p]; ring
  have heq := contourProfile_circle_endpoints hx h₂
  have hf : Continuous (contourProfile x) := by
    apply continuous_iff_continuousAt.mpr
    intro r
    exact (contourProfile_joint_continuousAt (r:=r) hx h₂).comp_of_eq (g:=fun t : ℝ × ℝ => contourProfile t.1 t.2)
      (f:=fun r : ℝ => (x,r)) (by fun_prop) rfl
  have hc : Continuous (AddCircle.liftIoc p (-Real.pi) (contourProfile x)) :=
    AddCircle.liftIoc_continuous (by rw [hp,heq.1,heq.2]) hf.continuousOn
  exact hc.comp (AddCircle.continuous_mk' p)

def wrappedConstrainedAngles {m : ℕ} (σ : Sign) (a : Fin m → ℝ) (i : Fin (m+1)) : ℝ :=
  principalAngle (constrainedAngles σ a i)

theorem angular_section_sum {m : ℕ} (σ : Sign) (a : Fin m → ℝ) : ∑ i,constrainedAngles σ a i=signAngle σ := by
  rw [Fin.sum_univ_castSucc]; simp [constrainedAngles]

theorem wrapped_constrained_mem {m : ℕ} (σ : Sign) (a : Fin m → ℝ) :
    wrappedConstrainedAngles σ a∈signedAngleCube σ (m+1) := by
  refine ⟨mem_univ_pi.mpr (fun i => Ioc_subset_Icc_self (principalAngle_window _)),?_⟩
  change ∏ i,anglePoint (principalAngle (constrainedAngles σ a i):ℂ)=signValue σ
  simp only [principalAngle_character,product_angle_character,←Complex.ofReal_sum,angular_section_sum]
  cases σ <;> simp [anglePoint,signAngle,signValue,Complex.exp_pi_mul_I]

def periodicCenter {m : ℕ} (σ : Sign) (x : ℝ) (a : Fin m → ℝ) : ℝ :=
  constrainedCenter x (wrappedConstrainedAngles σ a)

def periodicConstrainedGraph {m : ℕ} (σ : Sign) (x v : ℝ) (a : Fin m → ℝ) (i : Fin (m+1)) : ℂ :=
  (constrainedAngles σ a i:ℂ)+((v*(periodicContourProfile x (constrainedAngles σ a i)-periodicCenter σ x a):ℝ):ℂ)*I

theorem periodic_constrained_shift {m : ℕ} (σ : Sign) (x v : ℝ) (a : Fin m → ℝ) (i : Fin (m+1)) :
    ∃ k : ℤ, periodicConstrainedGraph σ x v a i=constrainedGraph x v (wrappedConstrainedAngles σ a) i+(k:ℂ)*(2*(Real.pi:ℂ)) := by
  obtain ⟨k,hk⟩ := principalAngle_shift (constrainedAngles σ a i)
  have he : (constrainedAngles σ a i:ℂ)=(wrappedConstrainedAngles σ a i:ℂ)+(k:ℂ)*(2*(Real.pi:ℂ)) := by exact_mod_cast hk
  refine ⟨k,?_⟩
  unfold periodicConstrainedGraph constrainedGraph deformedAngle
  rw [he]; dsimp [periodicContourProfile,periodicCenter,wrappedConstrainedAngles]; ring

theorem periodic_constrained_complex_sum {m : ℕ} (σ : Sign) (x v : ℝ) (a : Fin m → ℝ) :
    ∑ i,periodicConstrainedGraph σ x v a i=(signAngle σ:ℂ) := by
  have hsum := centered_profile_sum (Nat.succ_pos m) x (wrappedConstrainedAngles σ a)
  change (∑ i,(periodicContourProfile x (constrainedAngles σ a i)-periodicCenter σ x a))=0 at hsum
  simp only [periodicConstrainedGraph,Finset.sum_add_distrib,←Finset.sum_mul,←Complex.ofReal_sum,
    ←Finset.mul_sum,hsum,mul_zero,Complex.ofReal_zero,zero_mul,add_zero,angular_section_sum]

def complexSection {m : ℕ} (σ : Sign) (z : Fin m → ℂ) : Fin (m+1) → ℂ :=
  Fin.snoc z ((signAngle σ:ℂ)-∑ i,z i)

theorem periodic_graph_in_section {m : ℕ} (σ : Sign) (x v : ℝ) (a : Fin m → ℝ) :
    periodicConstrainedGraph σ x v a=complexSection σ (fun i => periodicConstrainedGraph σ x v a i.castSucc) := by
  have h := periodic_constrained_complex_sum σ x v a
  rw [Fin.sum_univ_castSucc] at h
  funext i
  cases i using Fin.lastCases with
  | cast i => simp [complexSection]
  | last => simpa only [complexSection,Fin.snoc_last] using (eq_sub_of_add_eq' h)

end
end LinIsing.ISO
