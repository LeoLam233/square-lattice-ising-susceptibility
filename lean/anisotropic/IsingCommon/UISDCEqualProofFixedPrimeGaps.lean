import IsingCommon.UISDCEqualProofPrimeArithmetic
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv

/-! UISDC 2098–2112. Sharp finite-prime spacing for the unequal neighboring
grid-angle family. The convex cosine-square-root estimate controls the
first gap at the real axis. -/
namespace LinIsing.UISDC.Radial.FixedPrime
noncomputable section
open Set Real Arithmetic
open scoped Topology
set_option maxHeartbeats 1200000

def step (p : ℕ) : ℝ := 2*Real.pi/p
def adjacent (p j : ℕ) : PrimeFamily:=⟨false,p,j,j+1⟩
def meshAngle (p j : ℕ) := theta (adjacent p j)

theorem trigonometric_numerator {y : ℝ} (hy : y∈Icc 0 Real.pi) : 0≤Real.sin y-y*Real.cos y := by
  let f:=fun x : ℝ => Real.sin x-x*Real.cos x
  have H (x : ℝ) : HasDerivAt f (x*Real.sin x) x:=by
    convert! (Real.hasDerivAt_sin x).sub ((hasDerivAt_id x).mul (Real.hasDerivAt_cos x)) using 1
    dsimp;ring
  have M : MonotoneOn f (Icc 0 Real.pi):=monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
    (fun x _ => (H x).continuousAt.continuousWithinAt) (fun x _ => (H x).hasDerivWithinAt) (by
      intro x hx;rw [interior_Icc] at hx
      exact mul_nonneg hx.1.le (Real.sin_nonneg_of_nonneg_of_le_pi hx.1.le hx.2.le))
  simpa [f] using M (left_mem_Icc.mpr Real.pi_pos.le) hy hy.1

theorem cos_sqrt_convex : ConvexOn ℝ (Icc 0 (Real.pi^2)) (fun u : ℝ => Real.cos (Real.sqrt u)) := by
  let f':=fun u : ℝ => -Real.sin (Real.sqrt u)/(2*Real.sqrt u)
  let f'':=fun u : ℝ => (Real.sin (Real.sqrt u)-Real.sqrt u*Real.cos (Real.sqrt u))/(4*(Real.sqrt u)^3)
  have hi {u : ℝ} (h : u∈interior (Icc 0 (Real.pi^2))) : 0<u ∧ Real.sqrt u≤Real.pi:=by
    rw [interior_Icc] at h
    exact ⟨h.1,(Real.sqrt_le_iff.mpr ⟨Real.pi_pos.le,h.2.le⟩)⟩
  apply convexOn_of_hasDerivWithinAt2_nonneg (f':=f') (f'':=f'') (convex_Icc _ _) (Real.continuous_cos.comp Real.continuous_sqrt).continuousOn
  · intro u hu
    have hs:=Real.hasDerivAt_sqrt (hi hu).1.ne'
    apply HasDerivAt.hasDerivWithinAt
    convert! (Real.hasDerivAt_cos (Real.sqrt u)).comp u hs using 1
    dsimp [f'];ring
  · intro u hu
    have hs:=Real.hasDerivAt_sqrt (hi hu).1.ne'
    have hy:=Real.sqrt_pos.mpr (hi hu).1
    apply HasDerivAt.hasDerivWithinAt
    convert! ((Real.hasDerivAt_sin _).comp u hs).neg.div (hs.const_mul 2) (by positivity : 2*Real.sqrt u≠0) using 1
    dsimp [f''];field_simp [hy.ne'];ring
  · intro u hu
    exact div_nonneg (trigonometric_numerator ⟨Real.sqrt_nonneg _,(hi hu).2⟩) (by positivity)

theorem average_half_angle {u v : ℝ} (hu : 0≤u) (hv : u≤v) (hv' : v≤Real.pi/2) :
    (u+v)/2≤Real.arccos ((Real.cos u+Real.cos v)/2) := by
  have h:=strictConcaveOn_cos_Icc.concaveOn.2 (show u∈Icc (-(Real.pi/2)) (Real.pi/2) from ⟨by linarith [Real.pi_pos],hv.trans hv'⟩)
    (show v∈Icc (-(Real.pi/2)) (Real.pi/2) from ⟨by linarith [Real.pi_pos],hv'⟩) (show (0:ℝ)≤1/2 by norm_num) (show (0:ℝ)≤1/2 by norm_num) (by norm_num)
  simp only [smul_eq_mul] at h
  have he : 1/2*u+1/2*v=(u+v)/2:=by ring
  rw [he] at h
  have hA:=Real.arccos_le_arccos (show (Real.cos u+Real.cos v)/2≤Real.cos ((u+v)/2) by linarith)
  rwa [Real.arccos_cos (by linarith) (by linarith [Real.pi_pos])] at hA

theorem first_angle_bound {h : ℝ} (hh : 0<h) (hπ : 2*h≤Real.pi/2) :
    Real.arccos ((Real.cos h+Real.cos (2*h))/2)≤Real.sqrt (5/2)*h := by
  have hsq : (2*h)^2≤Real.pi^2:= (sq_le_sq₀ (by positivity) Real.pi_pos.le).mpr (by linarith [Real.pi_pos])
  have H:=cos_sqrt_convex.2 (show h^2∈Icc 0 (Real.pi^2) from ⟨sq_nonneg _,by nlinarith [sq_nonneg h]⟩)
    (show (2*h)^2∈Icc 0 (Real.pi^2) from ⟨sq_nonneg _,hsq⟩) (show (0:ℝ)≤1/2 by norm_num) (show (0:ℝ)≤1/2 by norm_num) (by norm_num)
  simp only [smul_eq_mul,Real.sqrt_sq hh.le,Real.sqrt_sq (show 0≤2*h by positivity)] at H
  have he : 1/2*h^2+1/2*(2*h)^2=(5/2)*h^2:=by ring
  rw [he,Real.sqrt_mul (by norm_num),Real.sqrt_sq hh.le] at H
  have ha:=Real.arccos_le_arccos (show Real.cos (Real.sqrt (5/2)*h)≤(Real.cos h+Real.cos (2*h))/2 by linarith)
  rw [Real.arccos_cos (by positivity) (by
    have H':=Real.sq_sqrt (by norm_num : (0:ℝ)≤5/2)
    have hR : Real.sqrt (5/2)≤2:=by nlinarith [Real.sqrt_nonneg (5/2)]
    nlinarith [mul_le_mul_of_nonneg_right hR hh.le,Real.pi_pos])] at ha
  exact ha

theorem mesh_angle_formula (p j : ℕ) :
    meshAngle p j=Real.arccos ((Real.cos ((j:ℝ)*step p)+Real.cos (((j:ℝ)+1)*step p))/2) := by
  simp only [meshAngle,theta,adjacent,E,angle,Nat.cast_add,Nat.cast_one,step]
  congr 3 <;> ring

theorem adjacent_admissible {p j : ℕ} (hp : p.Prime) (hp₀ : 11≤p) (hj : 1≤j) (hjm : j<(p-1)/4) :
    Admissible (adjacent p j) := by
  have hp' : (0:ℝ)<p:=by exact_mod_cast hp.pos
  have h4 : 4*(j+1)<p:=by omega
  have hangle {k : ℕ} (hk : 4*k<p) : angle p k<Real.pi/2:=by
    unfold angle;apply (div_lt_iff₀ hp').mpr
    have H : (4:ℝ)*k<p:=by exact_mod_cast hk
    nlinarith [mul_lt_mul_of_pos_right H Real.pi_pos]
  dsimp only [Admissible,adjacent]
  exact ⟨hp,hp₀,hj,by omega,by omega,by omega,Nat.ne_of_lt (Nat.lt_succ_self _),Or.inl ⟨hangle (by omega),hangle h4⟩⟩

theorem mesh_local_geometry {p j : ℕ} (hp : p.Prime) (hp₀ : 11≤p) (hj : 1≤j) (hjm : j<(p-1)/4) :
    ((j:ℝ)+1/2)*step p≤meshAngle p j ∧ meshAngle p j<((j:ℝ)+1)*step p := by
  have A:=adjacent_admissible hp hp₀ hj hjm
  have h:=show 0<step p by dsimp [step];positivity
  have hu : 0≤(j:ℝ)*step p:=by positivity
  have hv : (j:ℝ)*step p<((j:ℝ)+1)*step p:=by linarith
  have hπ : ((j:ℝ)+1)*step p<Real.pi/2:=by
    have H:=(A.2.2.2.2.2.2.2.resolve_right (by simp [adjacent])).2
    change angle p (j+1)<Real.pi/2 at H
    convert H using 1;push_cast [angle,step];ring
  rw [mesh_angle_formula]
  constructor
  · have H:=average_half_angle hu hv.le hπ.le
    linarith
  · exact (averaged_angle_between hu hv (by linarith [Real.pi_pos])).2

theorem mesh_end_gaps {p : ℕ} (hp : p.Prime) (hp₀ : 11≤p) :
    meshAngle p 1≤Real.sqrt (5/2)*step p ∧ Real.pi/2-meshAngle p ((p-1)/4-1)≤5/4*step p := by
  let m:=(p-1)/4
  have hm : 2≤m:=by dsimp [m];omega
  have hp' : (0:ℝ)<p:=by exact_mod_cast hp.pos
  have hh : 0<step p:=by dsimp [step];positivity
  have hstep : (p:ℝ)*step p=2*Real.pi:=by dsimp [step];field_simp
  have hπ : 2*step p≤Real.pi/2:=by
    have H:=(mul_le_mul_of_nonneg_right (by exact_mod_cast hp₀ : (11:ℝ)≤p) hh.le)
    linarith
  constructor
  · rw [mesh_angle_formula]
    simpa only [Nat.cast_one,one_mul,show (1:ℝ)+1=2 by norm_num] using first_angle_bound hh hπ
  · have ho:=Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
    have hm4 : p≤4*m+3:=by dsimp [m];omega
    have hc : (p:ℝ)≤4*m+3:=by exact_mod_cast hm4
    have H:=(mesh_local_geometry hp hp₀ (show 1≤m-1 by omega) (show m-1<(p-1)/4 by change m-1<m;omega)).1
    have hcast : ((m-1:ℕ):ℝ)=(m:ℝ)-1:=by rw [Nat.cast_sub (by omega : 1≤m),Nat.cast_one]
    rw [hcast] at H
    change Real.pi/2-meshAngle p (m-1)≤5/4*step p
    linarith [mul_le_mul_of_nonneg_right hc hh.le]

end
end LinIsing.UISDC.Radial.FixedPrime
