import IsingCommon.ISOPhysicalConstrained

/-! On every common face of two original affine pieces the two
constrained graph maps have equal tangential differentials, including
the mean subtraction and the derivative of the dependent last angle.
The two induced orientations therefore cancel on the actual bulk form. -/
namespace LinIsing.ISO
noncomputable section
open Set Filter Complex Metric MeasureTheory
open scoped Topology BigOperators

inductive ProfilePiece where | left | interior | right

def pieceSlope (x : ℝ) : ProfilePiece → ℝ
  | .left | .right => outerProfileSlope x
  | .interior => 1
def pieceIntercept (x : ℝ) : ProfilePiece → ℝ
  | .left => outerProfileSlope x*Real.pi
  | .interior => 0
  | .right => -outerProfileSlope x*Real.pi
def pieceInterval (x : ℝ) : ProfilePiece → Set ℝ
  | .left => Icc (-Real.pi) (-endpointAngle x)
  | .interior => Icc (-endpointAngle x) (endpointAngle x)
  | .right => Icc (endpointAngle x) Real.pi
def pieceValue (x : ℝ) (p : ProfilePiece) (k : ℤ) (r : ℝ) : ℝ :=
  pieceIntercept x p+pieceSlope x p*(r-(k:ℝ)*(2*Real.pi))

theorem on_translated_piece {x r : ℝ} (hx : 0<x) (h₂ : x<2) (p : ProfilePiece) (k : ℤ)
    (hr : r-(k:ℝ)*(2*Real.pi)∈pieceInterval x p) :
    pieceValue x p k r=periodicContourProfile x r := by
  let u := r-(k:ℝ)*(2*Real.pi)
  have hb := endpointAngle_range hx h₂
  have hu : u∈Icc (-Real.pi) Real.pi := by
    cases p <;> change _∈Icc _ _ at hr <;> exact ⟨by linarith [hr.1],by linarith [hr.2]⟩
  have hpc : periodicContourProfile x u=contourProfile x u := by
    rcases eq_or_lt_of_le hu.1 with he|he
    · rw [←he,←(periodic_profile x) (-Real.pi),show -Real.pi+2*Real.pi=Real.pi by ring]
      change contourProfile x (principalAngle Real.pi)=contourProfile x (-Real.pi)
      rw [principalAngle_eq ⟨by linarith [Real.pi_pos],le_rfl⟩,(contourProfile_circle_endpoints hx h₂).1,(contourProfile_circle_endpoints hx h₂).2]
    · exact congrArg (contourProfile x) (principalAngle_eq ⟨he,hu.2⟩)
  rw [←((periodic_profile x).int_mul k).sub_eq r,hpc]
  cases p with
  | left => exact (contourProfile_left_line hx h₂ hr.2).symm
  | right => exact (contourProfile_right_line hx h₂ hr.1).symm
  | interior =>
    have hh : |u|≤endpointAngle x := abs_le.mpr hr
    rw [contourProfile_inner hh]; simp [pieceValue,pieceIntercept,pieceSlope,u]

def cellGraph {m : ℕ} (σ : Sign) (x : ℝ) (p : Fin (m+1) → ProfilePiece) (k : Fin (m+1) → ℤ)
    (w : ParameterBox (m+1)) (j : Fin m) : ℂ :=
  let z := fun i => pieceValue x (p i) (k i) (constrainedAngles σ (Fin.tail w) i)
  (w j.succ:ℂ)+((w 0*(z j.castSucc-(∑ i,z i)/((m+1:ℕ):ℝ)):ℝ):ℂ)*I

theorem cellGraph_eq_physical {m : ℕ} (σ : Sign) {x : ℝ} (hx : 0<x) (h₂ : x<2) (p : Fin (m+1) → ProfilePiece) (k : Fin (m+1) → ℤ)
    (w : ParameterBox (m+1)) (hw : ∀ i,constrainedAngles σ (Fin.tail w) i-(k i:ℝ)*(2*Real.pi)∈pieceInterval x (p i)) :
    cellGraph σ x p k w=profileHomotopy σ (periodicContourProfile x) w := by
  funext j
  simp only [cellGraph,profileHomotopy,profileMean,fun i => on_translated_piece hx h₂ (p i) (k i) (hw i)]
  simp only [constrainedAngles,Fin.snoc_castSucc,Fin.tail]

theorem cellGraph_smooth {m : ℕ} (σ : Sign) (x : ℝ) (p : Fin (m+1) → ProfilePiece) (k : Fin (m+1) → ℤ) :
    ContDiff ℝ 2 (cellGraph σ x p k) := by
  have hr (i : Fin (m+1)) : ContDiff ℝ 2 (fun w : ParameterBox (m+1) => constrainedAngles σ (Fin.tail w) i) := by
    cases i using Fin.lastCases with
    | cast i => simp only [constrainedAngles,Fin.snoc_castSucc,Fin.tail]; fun_prop
    | last => simp only [constrainedAngles,Fin.snoc_last,Fin.tail]; fun_prop
  have hz (i : Fin (m+1)) : ContDiff ℝ 2 (fun w : ParameterBox (m+1) => pieceValue x (p i) (k i) (constrainedAngles σ (Fin.tail w) i)) := by
    unfold pieceValue; fun_prop (disch := assumption)
  apply contDiff_pi.mpr
  intro j
  have hδ : ContDiff ℝ 2 (fun w : ParameterBox (m+1) => (∑ i,pieceValue x (p i) (k i) (constrainedAngles σ (Fin.tail w) i))/((m+1:ℕ):ℝ)) := by
    fun_prop (disch := assumption)
  have hci : ContDiff ℝ 2 (fun w : ParameterBox (m+1) => w j.succ) := by fun_prop
  have hct : ContDiff ℝ 2 (fun w : ParameterBox (m+1) => w 0) := by fun_prop
  have hc : ContDiff ℝ 2 ((↑):ℝ → ℂ) := Complex.ofRealCLM.contDiff
  exact (hc.comp hci).add ((hc.comp (hct.mul ((hz j.castSucc).sub hδ))).mul contDiff_const)

theorem rawAngle_affine_line {m : ℕ} (σ : Sign) (w h : ParameterBox (m+1)) (t : ℝ) (i : Fin (m+1)) :
    constrainedAngles σ (Fin.tail (w+t•h)) i=constrainedAngles σ (Fin.tail w) i+t*rawAngleDirection h i := by
  cases i using Fin.lastCases with
  | cast i => simp [constrainedAngles,rawAngleDirection,Fin.tail,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  | last =>
    simp only [constrainedAngles,rawAngleDirection,Fin.snoc_last,Fin.tail,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_add_distrib,←Finset.mul_sum]; ring

theorem shared_face_tangent {m : ℕ} (σ : Sign) {x : ℝ} (hx : 0<x) (h₂ : x<2)
    (p q : Fin (m+1) → ProfilePiece) (k l : Fin (m+1) → ℤ) (w h : ParameterBox (m+1))
    (hp : ∀ i,constrainedAngles σ (Fin.tail w) i-(k i:ℝ)*(2*Real.pi)∈pieceInterval x (p i))
    (hq : ∀ i,constrainedAngles σ (Fin.tail w) i-(l i:ℝ)*(2*Real.pi)∈pieceInterval x (q i))
    (hv : ∀ i,pieceSlope x (p i)≠pieceSlope x (q i) → rawAngleDirection h i=0) :
    fderiv ℝ (cellGraph σ x p k) w h=fderiv ℝ (cellGraph σ x q l) w h := by
  let P := fun t : ℝ => w+t•h
  have hb (i : Fin (m+1)) := (on_translated_piece hx h₂ (p i) (k i) (hp i)).trans (on_translated_piece hx h₂ (q i) (l i) (hq i)).symm
  have he (t : ℝ) (i : Fin (m+1)) : pieceValue x (p i) (k i) (constrainedAngles σ (Fin.tail (P t)) i)=pieceValue x (q i) (l i) (constrainedAngles σ (Fin.tail (P t)) i) := by
    rw [show P t=w+t•h by rfl,rawAngle_affine_line]
    rcases eq_or_ne (pieceSlope x (p i)) (pieceSlope x (q i)) with e|e
    · have hbase := hb i; unfold pieceValue at hbase ⊢; rw [e] at hbase ⊢
      linear_combination hbase
    · rw [hv i e,mul_zero,add_zero]; exact hb i
  have hline : cellGraph σ x p k ∘ P=cellGraph σ x q l ∘ P := by
    funext t j; simp only [Function.comp_apply,cellGraph,he]
  have hw : w=P 0 := by simp [P]
  have hP : HasDerivAt P h 0 := by simpa [P] using (((hasDerivAt_id (0:ℝ)).smul_const h).const_add w)
  have ha := ((cellGraph_smooth σ x p k).differentiable (by norm_num) w).hasFDerivAt.comp_hasDerivAt_of_eq 0 hP hw
  have hb' := ((cellGraph_smooth σ x q l).differentiable (by norm_num) w).hasFDerivAt.comp_hasDerivAt_of_eq 0 hP hw
  rw [hline] at ha
  exact ha.unique hb'

theorem opposite_shared_faces_cancel {m : ℕ} (σ : Sign) {x : ℝ} (hx : 0<x) (h₂ : x<2) (E : ℂ)
    (p q : Fin (m+1) → ProfilePiece) (k l : Fin (m+1) → ℤ) (w : ParameterBox (m+1))
    (hp : ∀ i,constrainedAngles σ (Fin.tail w) i-(k i:ℝ)*(2*Real.pi)∈pieceInterval x (p i))
    (hq : ∀ i,constrainedAngles σ (Fin.tail w) i-(l i:ℝ)*(2*Real.pi)∈pieceInterval x (q i))
    (v : Fin m → ParameterBox (m+1)) (j : Fin m) (hv : ∀ b i,pieceSlope x (p i)≠pieceSlope x (q i) → rawAngleDirection (v b) i=0) :
    homotopyVolume (sectionBulk σ E) (cellGraph σ x p k) w v+
      homotopyVolume (sectionBulk σ E) (cellGraph σ x q l) w (Function.update v j (-(v j)))=0 := by
  let V := homotopyVolume (sectionBulk σ E) (cellGraph σ x q l) w
  have hV : V (Function.update v j (-(v j)))= -V v := by
    change V.toAlternatingMap _= -V.toAlternatingMap _
    simpa only [Function.update_eq_self] using V.toAlternatingMap.map_update_neg v j (v j)
  have ht (i : Fin m) := shared_face_tangent σ hx h₂ p q k l w (v i) hp hq (hv i)
  have hG := (cellGraph_eq_physical σ hx h₂ p k w hp).trans (cellGraph_eq_physical σ hx h₂ q l w hq).symm
  change _+V (Function.update v j (-(v j)))=0
  rw [hV,←sub_eq_add_neg,sub_eq_zero]
  change physicalRealVolume _ _ (fun i => fderiv ℝ (cellGraph σ x p k) w (v i))=physicalRealVolume _ _ (fun i => fderiv ℝ (cellGraph σ x q l) w (v i))
  rw [hG]; simp only [ht]

end
end LinIsing.ISO
