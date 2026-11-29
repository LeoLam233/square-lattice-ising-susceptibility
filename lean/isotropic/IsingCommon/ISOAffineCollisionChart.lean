import IsingCommon.ISOSharedFaces
import IsingCommon.ISOCollisionCutoff

/-! An actual signed collision chart in independent angular coordinates.
The dependent last angle differs by one integer period, the three-piece
profile reduces to its middle branch, and its mean is exactly q. -/
namespace LinIsing.ISO
noncomputable section
open Set Filter Complex Metric MeasureTheory
open scoped Topology BigOperators

theorem constrained_grid_winding {m : ℕ} {σ : Sign} {q : ℝ} (hg : onGrid σ (m+1) q) :
    ∃ k : ℤ, signAngle σ-((m+1:ℕ):ℝ)*q=(k:ℝ)*(2*Real.pi) := by
  have h₁ : exp ((signAngle σ:ℂ)*I)=signValue σ := by cases σ <;> simp [signAngle,signValue,Complex.exp_pi_mul_I]
  have he := Complex.exp_eq_exp_iff_exists_int.mp (h₁.trans ((onGrid_exp_iff σ (m+1) q).mp hg).symm)
  obtain ⟨k,hk⟩ := he
  have hi := congrArg Complex.im hk
  simp [Complex.mul_im,Complex.mul_re] at hi
  push_cast
  exact ⟨k,by linarith⟩

def lastWinding {m : ℕ} (k : ℤ) : Fin (m+1) → ℤ := Fin.snoc (fun _ => 0) k

theorem independentAngles_raw {m : ℕ} (a : Fin m → ℝ) (i : Fin (m+1)) :
    independentAngles a i=Fin.snoc (α:=fun _ : Fin (m+1) => ℝ) a (-∑ j,a j) i := rfl

theorem raw_collision_coordinates {m : ℕ} {σ : Sign} {q : ℝ} {k : ℤ} (hk : signAngle σ-((m+1:ℕ):ℝ)*q=(k:ℝ)*(2*Real.pi)) (a : Fin m → ℝ) (i : Fin (m+1)) :
    constrainedAngles σ a i=q+independentAngles (a-centerVector m q) i+(lastWinding k i:ℝ)*(2*Real.pi) := by
  rw [independentAngles_raw,constrainedAngles]
  cases i using Fin.lastCases with
  | cast i => simp [lastWinding,centerVector]
  | last =>
    simp only [Fin.snoc_last,Pi.sub_apply,centerVector,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,lastWinding,nsmul_eq_mul]
    push_cast at hk; linarith

theorem all_angles_on_inner_sheet {m : ℕ} {σ : Sign} {x q : ℝ} (hx : 0<x) (h₂ : x<2) (hc : isCollision σ x (m+1) q)
    {a : Fin m → ℝ} (ha : chartRadius q a<endpointAngle x-|q|) (i : Fin (m+1)) :
    periodicContourProfile x (constrainedAngles σ a i)=q+independentAngles (a-centerVector m q) i := by
  obtain ⟨k,hk⟩ := constrained_grid_winding hc.2.1
  let y := independentAngles (a-centerVector m q)
  have h₁ : |y i|≤chartRadius q a := by
    change ‖(realTangentMap (a-centerVector m q) : AnglesEuclidean (m+1)) i‖≤_
    exact PiLp.norm_apply_le _ _
  have h₂b : |q+y i|<endpointAngle x := (abs_add_le _ _).trans_lt (by linarith)
  have hraw := raw_collision_coordinates hk a i
  have hp : constrainedAngles σ a i-(lastWinding k i:ℝ)*(2*Real.pi)∈pieceInterval x .interior := by
    rw [hraw,add_sub_cancel_right]; exact abs_le.mp h₂b.le
  rw [←on_translated_piece hx h₂ .interior (lastWinding k i) hp]
  simp [pieceValue,pieceSlope,pieceIntercept,hraw]

theorem collision_chart_mean {m : ℕ} {σ : Sign} {x q : ℝ} (hx : 0<x) (h₂ : x<2) (hc : isCollision σ x (m+1) q)
    {a : Fin m → ℝ} (ha : chartRadius q a<endpointAngle x-|q|) :
    profileMean σ (periodicContourProfile x) a=q := by
  rw [profileMean]
  simp only [all_angles_on_inner_sheet hx h₂ hc ha,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,independentAngles_sum,add_zero]
  field_simp

def affineCollisionHomotopy {m : ℕ} (q : ℝ) (w : ParameterBox (m+1)) (i : Fin m) : ℂ :=
  (w i.succ:ℂ)+((w 0*(w i.succ-q):ℝ):ℂ)*I

theorem exact_collision_homotopy {m : ℕ} {σ : Sign} {x q : ℝ} (hx : 0<x) (h₂ : x<2) (hc : isCollision σ x (m+1) q)
    {w : ParameterBox (m+1)} (hw : chartRadius q (Fin.tail w)<endpointAngle x-|q|) :
    profileHomotopy σ (periodicContourProfile x) w=affineCollisionHomotopy q w := by
  funext i
  have he := all_angles_on_inner_sheet hx h₂ hc hw i.castSucc
  change periodicContourProfile x (Fin.snoc (α:=fun _ : Fin (m+1) => ℝ) (Fin.tail w) _ i.castSucc)=
    q+Fin.snoc (α:=fun _ : Fin (m+1) => ℝ) (Fin.tail w-centerVector m q) _ i.castSucc at he
  simp only [Fin.snoc_castSucc,Pi.sub_apply,centerVector,Fin.tail] at he
  rw [show q+(w i.succ-q)=w i.succ by ring] at he
  simp only [profileHomotopy,affineCollisionHomotopy,he,collision_chart_mean hx h₂ hc hw]

theorem exact_collision_homotopy_germ {m : ℕ} {σ : Sign} {x q : ℝ} (hx : 0<x) (h₂ : x<2) (hc : isCollision σ x (m+1) q)
    {w : ParameterBox (m+1)} (hw : chartRadius q (Fin.tail w)<endpointAngle x-|q|) :
    profileHomotopy σ (periodicContourProfile x)=ᶠ[𝓝 w] affineCollisionHomotopy q := by
  have ht : Continuous (fun z : ParameterBox (m+1) => Fin.tail z) := continuous_pi (fun j => continuous_apply j.succ)
  have hr := (chartRadius_continuous (m:=m) q).comp ht
  filter_upwards [hr.continuousAt (Iio_mem_nhds hw)] with u hu
  exact exact_collision_homotopy hx h₂ hc hu

end
end LinIsing.ISO
