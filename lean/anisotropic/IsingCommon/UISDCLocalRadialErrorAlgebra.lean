import IsingCommon.UISDCLocalRealDensityComparison
import IsingCommon.UISDCLocalFourthGeometry

/-! The actual angular powers and the change from Q to the radial beta
coordinate x give the complete (1+x) denominator of manuscript 2473–2480. -/
namespace LinIsing.UISDC.Negative
noncomputable section
open Set Filter Complex Metric
open IsingBulk.AnisoF002.NegativeHT.Angular
open scoped Topology BigOperators

def radialNumerator (x W : ℝ) := (Real.sqrt x)^3*Real.sqrt W+x^2*(W+1)

theorem physical_shape_powers {d : ℕ} (r : ℝ) (hr : 0≤r) (θ : AngularSphere d) :
    let v := complexify (r • θ.val)
    let N := ((d+1:ℕ):ℝ)
    (∑ i,‖(v:Fin (d+1)→ℂ) i‖^3)≤r^3*Real.sqrt (Fourth.W θ/N) ∧
    (∑ i,‖(v:Fin (d+1)→ℂ) i‖^4)=r^4*Fourth.W θ/N ∧ displacementSquare (d+1) v=r^2 := by
  have h (i : Fin (d+1)) : ‖(complexify (r • θ.val):Fin (d+1)→ℂ) i‖=|r*(θ.val:Ambient d) i| := by
    change ‖(((r • θ.val:constrainedPlane d):Ambient d) i:ℂ)‖=_
    rw [Complex.norm_real,Real.norm_eq_abs]
    rfl
  simp only [h]
  have h₁ := Fourth.scaled_cubic_le θ r
  rw [abs_of_nonneg hr] at h₁
  refine ⟨h₁,?_,?_⟩
  · simpa only [Even.pow_abs (show Even 4 by decide)] using Fourth.scaled_fourth_eq θ r
  · rw [(complexify_square _).2,norm_smul,Real.norm_eq_abs,abs_of_nonneg hr]
    simp

theorem shape_polar_profile {d : ℕ} (r : ℝ) (hr : 0≤r) (θ : AngularSphere d) :
    let v := complexify (r • θ.val)
    let N := ((d+1:ℕ):ℝ)
    shapeRemainder (v:Fin (d+1)→ℂ)≤(r^3*Real.sqrt (Fourth.W θ/N)+r^4*(Fourth.W θ+1))/N := by
  obtain ⟨h₁,h₂,h₃⟩ := physical_shape_powers r hr θ
  dsimp only at h₁ h₂ h₃ ⊢
  unfold shapeRemainder
  rw [h₂,h₃]
  have h := div_le_div_of_nonneg_right h₁ (Nat.cast_nonneg (α:=ℝ) (d+1))
  exact (add_le_add (add_le_add h (le_refl _)) (le_refl _)).trans_eq (by ring)

theorem scaled_radial_profile {N X B R W : ℝ} (hN : 0<N) (hX : 0≤X) (hB : 1≤B) (hR : 0≤R)
    (hW : 0≤W) (hr : R^2≤B*X/N) :
    N^2*(R^3*Real.sqrt (W/N)+R^4*(W+1))≤B^4*radialNumerator X W := by
  let u := Real.sqrt N
  let x := Real.sqrt X
  have hu : 0<u := Real.sqrt_pos.mpr hN
  have hx : 0≤x := Real.sqrt_nonneg _
  have hu' : u^2=N := Real.sq_sqrt hN.le
  have hx' : x^2=X := Real.sq_sqrt hX
  have hB0 := (show (0:ℝ)≤1 by norm_num).trans hB
  have hRX : (R*u)^2≤B*X := by rw [mul_pow,hu'];exact (le_div_iff₀ hN).mp hr
  have hB₂ : B≤B^2 := by nlinarith only [mul_nonneg hB0 (sub_nonneg.mpr hB)]
  have hBX := mul_le_mul_of_nonneg_right hB₂ hX
  have hR' : R*u≤B*x := by
    have hs : (R*u)^2≤(B*x)^2 := by rw [mul_pow B x,hx'];exact hRX.trans hBX
    exact (sq_le_sq₀ (mul_nonneg hR hu.le) (mul_nonneg hB0 hx)).mp hs
  have h₃ := pow_le_pow_left₀ (mul_nonneg hR hu.le) hR' 3
  have h₄ := pow_le_pow_left₀ (mul_nonneg hR hu.le) hR' 4
  have hold : B^3≤B^4 := by simpa only [pow_succ,mul_one] using mul_le_mul_of_nonneg_left hB (show 0≤B^3 by positivity)
  have hleft : N^2*R^3*Real.sqrt (W/N)=(R*u)^3*Real.sqrt W := by
    rw [Real.sqrt_div hW,←hu']
    rw [Real.sqrt_sq hu.le]
    field_simp
  have hright : N^2*R^4=(R*u)^4 := by rw [←hu'];ring
  rw [mul_add,←mul_assoc,←mul_assoc,hleft,hright]
  simp only [mul_pow] at h₃ h₄
  have hx₄ : x^4=X^2 := by rw [show 4=2*2 from rfl,pow_mul,hx']
  rw [hx₄] at h₄
  change _≤B^4*(x^3*Real.sqrt W+X^2*(W+1))
  have eqL : R^3*u^3=(R*u)^3 := (mul_pow ..).symm
  have eqR : R^4*u^4=(R*u)^4 := (mul_pow ..).symm
  rw [eqL] at h₃
  rw [eqR] at h₄
  have hC := h₃.trans (mul_le_mul_of_nonneg_right hold (by positivity : 0≤x^3))
  linarith only [mul_le_mul_of_nonneg_right hC (Real.sqrt_nonneg W),mul_le_mul_of_nonneg_right h₄ (show 0≤W+1 by linarith)]

end
end LinIsing.UISDC.Negative
