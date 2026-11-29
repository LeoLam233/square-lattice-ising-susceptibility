import IsingCommon.ISOGraphLift
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.Analysis.Complex.RealDeriv

/-! Stokes on an actual affine piece of the vertical angle graph.
The pullback of F(z) dz is closed by complex differentiability.
The two vertical edge integrals are retained to cancel against
adjacent pieces or periodic faces. -/
namespace LinIsing.ISO
noncomputable section
open Set Filter Complex MeasureTheory
open scoped Topology Interval

def realToComplexPair (p : ℝ × ℝ) : ℂ × ℂ := ((p.1:ℂ),(p.2:ℂ))

private theorem real_pair_diff {F : ℂ × ℂ → ℂ} {p : ℝ × ℝ}
    (ha : AnalyticAt ℂ F (realToComplexPair p)) :
    DifferentiableAt ℝ (fun t => F (realToComplexPair t)) p :=
  (ha.differentiableAt.restrictScalars ℝ).comp p (by unfold realToComplexPair; fun_prop)

private theorem real_pair_x {F : ℂ × ℂ → ℂ} {p : ℝ × ℝ} {d : ℂ}
    (ha : AnalyticAt ℂ F (realToComplexPair p)) (hg : HasDerivAt (fun z : ℂ => F (z,(p.2:ℂ))) d (p.1:ℂ)) :
    fderiv ℝ (fun t => F (realToComplexPair t)) p (1,0)=d := by
  have ht : HasDerivAt (fun t : ℝ => (t,p.2)) ((1,0):ℝ × ℝ) p.1 := (hasDerivAt_id p.1).prodMk (hasDerivAt_const _ _)
  exact ((real_pair_diff ha).hasFDerivAt.comp_hasDerivAt (f:=fun t : ℝ => (t,p.2)) p.1 ht).unique hg.comp_ofReal

private theorem real_pair_y {F : ℂ × ℂ → ℂ} {p : ℝ × ℝ} {d : ℂ}
    (ha : AnalyticAt ℂ F (realToComplexPair p)) (hg : HasDerivAt (fun z : ℂ => F ((p.1:ℂ),z)) d (p.2:ℂ)) :
    fderiv ℝ (fun t => F (realToComplexPair t)) p (0,1)=d := by
  have ht : HasDerivAt (fun t : ℝ => (p.1,t)) ((0,1):ℝ × ℝ) p.2 := (hasDerivAt_const _ _).prodMk (hasDerivAt_id p.2)
  exact ((real_pair_diff ha).hasFDerivAt.comp_hasDerivAt (f:=fun t : ℝ => (p.1,t)) p.2 ht).unique hg.comp_ofReal

def pieceD (α β : ℝ) (r : ℂ) : ℂ := (α:ℂ)+(β:ℂ)*r
def pieceAngle (α β : ℝ) (p : ℂ × ℂ) : ℂ := p.1+p.2*I*pieceD α β p.1
def pieceX (β : ℝ) (t : ℂ) : ℂ := 1+t*I*(β:ℂ)
def pieceT (α β : ℝ) (r : ℂ) : ℂ := I*pieceD α β r

private theorem pieceD_deriv (α β : ℝ) (r : ℂ) : HasDerivAt (pieceD α β) (β:ℂ) r := by
  exact (((hasDerivAt_id r).const_mul (β:ℂ)).const_add (α:ℂ)).congr_deriv (by ring)

private theorem piece_X_deriv (α β : ℝ) (p : ℂ × ℂ) :
    HasDerivAt (fun z : ℂ => pieceAngle α β (z,p.2)) (pieceX β p.2) p.1 := by
  simpa [pieceAngle,pieceX] using (hasDerivAt_id p.1).fun_add ((pieceD_deriv α β p.1).const_mul (p.2*I))

private theorem piece_T_deriv (α β : ℝ) (p : ℂ × ℂ) :
    HasDerivAt (fun z : ℂ => pieceAngle α β (p.1,z)) (pieceT α β p.1) p.2 := by
  simpa [pieceAngle,pieceT,mul_assoc] using (((hasDerivAt_id p.2).mul_const I).mul_const (pieceD α β p.1)).const_add p.1

theorem affine_graph_stokes (F : ℂ → ℂ) (α β a b v : ℝ) (hab : a≤b) (hv : 0≤v)
    (ha : ∀ r∈Icc a b, ∀ t∈Icc 0 v, AnalyticAt ℂ F (pieceAngle α β ((r:ℂ),(t:ℂ)))) :
    (∫ r in a..b, pieceX β v*F (pieceAngle α β ((r:ℂ),(v:ℂ)))) -
      (∫ r in a..b, F (r:ℂ)) =
    (∫ t in 0..v, pieceT α β b*F (pieceAngle α β ((b:ℂ),(t:ℂ)))) -
      (∫ t in 0..v, pieceT α β a*F (pieceAngle α β ((a:ℂ),(t:ℂ)))) := by
  let A := fun p : ℂ × ℂ => -(pieceT α β p.1)*F (pieceAngle α β p)
  let B := fun p : ℂ × ℂ => pieceX β p.2*F (pieceAngle α β p)
  let aR := fun p : ℝ × ℝ => A (realToComplexPair p)
  let bR := fun p : ℝ × ℝ => B (realToComplexPair p)
  let S := Icc (a,(0:ℝ)) (b,v)
  have hshape (p : ℂ × ℂ) : AnalyticAt ℂ (pieceAngle α β) p := by
    unfold pieceAngle pieceD
    exact analyticAt_fst.add ((analyticAt_snd.mul analyticAt_const).mul (analyticAt_const.add (analyticAt_const.mul analyticAt_fst)))
  have hAB {p : ℝ × ℝ} (hp : p∈S) : AnalyticAt ℂ A (realToComplexPair p) ∧ AnalyticAt ℂ B (realToComplexPair p) := by
    have hF := (ha _ ⟨hp.1.1,hp.2.1⟩ _ ⟨hp.1.2,hp.2.2⟩).comp (f:=pieceAngle α β) (hshape (realToComplexPair p))
    refine ⟨?_,?_⟩
    · exact (analyticAt_const.mul (analyticAt_const.add (analyticAt_const.mul analyticAt_fst))).neg.mul hF
    · exact (analyticAt_const.add ((analyticAt_snd.mul analyticAt_const).mul analyticAt_const)).mul hF
  have hDf {p : ℝ × ℝ} (hp : p∈S) : DifferentiableAt ℝ aR p := real_pair_diff (hAB hp).1
  have hDg {p : ℝ × ℝ} (hp : p∈S) : DifferentiableAt ℝ bR p := real_pair_diff (hAB hp).2
  have hclosed (p : ℝ × ℝ) (hp : p∈S) :
      fderiv ℝ aR p (1,0)+fderiv ℝ bR p (0,1)=0 := by
    let P := realToComplexPair p
    let z := pieceAngle α β P
    have hF : HasDerivAt F (deriv F z) z := (ha _ ⟨hp.1.1,hp.2.1⟩ _ ⟨hp.1.2,hp.2.2⟩).differentiableAt.hasDerivAt
    have hx := hF.comp P.1 (piece_X_deriv α β P)
    have ht := hF.comp P.2 (piece_T_deriv α β P)
    have dT : HasDerivAt (fun r : ℂ => -pieceT α β r) (-(I*(β:ℂ))) P.1 := ((pieceD_deriv α β P.1).const_mul I).neg
    have dX : HasDerivAt (pieceX β) (I*(β:ℂ)) P.2 := by
      exact ((((hasDerivAt_id P.2).mul_const I).mul_const (β:ℂ)).const_add 1).congr_deriv (by ring)
    have hA := real_pair_x (hAB hp).1 (dT.fun_mul hx)
    have hB := real_pair_y (hAB hp).2 (dX.fun_mul ht)
    change fderiv ℝ (fun t => A (realToComplexPair t)) p (1,0)+fderiv ℝ (fun t => B (realToComplexPair t)) p (0,1)=0
    rw [hA,hB]; dsimp only [P,realToComplexPair]; ring
  have Hzero : EqOn (fun p : ℝ × ℝ => fderiv ℝ aR p (1,0)+fderiv ℝ bR p (0,1)) (fun _ => 0) S := hclosed
  have hint : IntegrableOn (fun p : ℝ × ℝ => fderiv ℝ aR p (1,0)+fderiv ℝ bR p (0,1)) S :=
    (integrableOn_zero : IntegrableOn (fun _ : ℝ × ℝ => (0:ℂ)) S).congr_fun Hzero.symm measurableSet_Icc
  have h := integral_divergence_prod_Icc_of_hasFDerivAt_of_le aR bR (fderiv ℝ aR) (fderiv ℝ bR) (a,0) (b,v) ⟨hab,hv⟩
    (fun _ ht => (hDf ht).continuousAt.continuousWithinAt) (fun _ ht => (hDg ht).continuousAt.continuousWithinAt)
    (fun p hp => (hDf (p:=p) ⟨⟨hp.1.1.le,hp.2.1.le⟩,⟨hp.1.2.le,hp.2.2.le⟩⟩).hasFDerivAt)
    (fun p hp => (hDg (p:=p) ⟨⟨hp.1.1.le,hp.2.1.le⟩,⟨hp.1.2.le,hp.2.2.le⟩⟩).hasFDerivAt) hint
  rw [setIntegral_congr_fun measurableSet_Icc Hzero,integral_zero] at h
  simp only [aR,bR,A,B,realToComplexPair,neg_mul,intervalIntegral.integral_neg,
    Complex.ofReal_zero,pieceAngle,pieceX,zero_mul,add_zero,one_mul] at h ⊢
  linear_combination -h

end
end LinIsing.ISO
