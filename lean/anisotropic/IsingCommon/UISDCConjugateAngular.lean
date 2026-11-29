import IsingCommon.UISDCOrientationTargets
import IsingCommon.ISOSignedJets
import Mathlib.Analysis.Calculus.FDeriv.Star
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Complex conjugation of the decaying roots, the constrained real angular integral, its sheet, and its mixed derivatives (§7.2). Integrated from R3's independent `ReflectedAngularFamily.lean`. -/
namespace LinIsing.UISDC.Orientation
noncomputable section
open Set Filter Complex MeasureTheory Negative Angular
open scoped Topology ComplexConjugate
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

theorem angular_root_conj_upper {W : ℂ} (hW : 0<W.im) : Angular.root (conj W)=conj (Angular.root W) := by
  have hn:=(physical_upper_root hW).2.1
  have hroot : Angular.root W=ISO.upperRoot W := Angular.root_of_decaying (ISO.upperRoot_solves W) hn
  rw [hroot]
  apply Angular.root_of_decaying
  · change conj (ISO.upperRoot W)^2-2*conj W*conj (ISO.upperRoot W)+1=0
    simpa only [map_add,map_sub,map_mul,map_pow,map_ofNat,map_one,map_zero] using congrArg conj (ISO.upperRoot_solves W)
  · simpa only [norm_conj] using hn


theorem coefficient_upper_conjugated (n : ℕ) (ℓ : ℂ) (W : ℝ→ℂ) (hW : ∀ q,0<(W q).im) :
    Angular.coefficient n false (conj ℓ) (fun q=>conj (W q))=conj (Angular.coefficient n false ℓ W) := by
  have integ (d : ℕ) (x : Fin d→ℝ) :
      coefficientIntegrand d false (fun q=>conj (W q)) x=conj (coefficientIntegrand d false W x) := by
    simp only [coefficientIntegrand,oneBody,pair,show kernelSign false=(1:ℂ) from rfl,
      angular_root_conj_upper (hW _),map_div₀,map_mul,map_add,map_sub,map_one,map_prod,map_pow,map_ofNat,conj_ofReal]
  cases n with
  | zero => simp [coefficient]
  | succ d =>
    rw [coefficient,coefficient,map_mul,map_div₀,←Complex.exp_conj,←integral_conj]
    simp only [map_pow,map_natCast,map_mul,map_div₀,map_ofNat,conj_ofReal,integ]

theorem reflected_log (m : ℤ) {B : ℂ} (hB : B.im≠0) :
    chosenLog (-m) (conj B)=conj (chosenLog m B) := by
  have ha : B.arg≠Real.pi:=fun h=>hB (Complex.arg_eq_pi_iff.mp h).2
  simp [chosenLog,Complex.log_conj B ha,map_add,map_mul,Complex.conj_I,map_ofNat]

/-- Conjugating both the edge and every auxiliary parameter preserves the
norm of each fixed mixed complex derivative. The formula also applies to
all of the normalized positive and negative-even family estimates in (iii). -/
theorem reflected_mixed_derivative {d : ℕ} (I : List (Fin d)) (j : ℕ)
    (f : ℂ→(Fin d→ℂ)→ℂ) (z : ℂ) (η : Fin d→ℂ) :
    Collar.mixedDerivative I j (fun w ξ=>conj (f (conj w) (star ξ))) z η=
      conj (Collar.mixedDerivative I j f (conj z) (star η)) := by
  have hp (A : List (Fin d)) (g : (Fin d→ℂ)→ℂ) (ξ : Fin d→ℂ) :
      Collar.parameterDerivative A (fun y=>conj (g (star y))) ξ=
        conj (Collar.parameterDerivative A g (star ξ)) := by
    induction A generalizing ξ with
    | nil => rfl
    | cons i A ih =>
      change deriv (fun x=>Collar.parameterDerivative A (fun y=>conj (g (star y))) (Function.update ξ i x)) (ξ i)=
        conj (deriv (fun x=>Collar.parameterDerivative A g (Function.update (star ξ) i x)) (conj (ξ i)))
      have q : (fun x=>Collar.parameterDerivative A (fun y=>conj (g (star y))) (Function.update ξ i x))=
          conj∘(fun x=>Collar.parameterDerivative A g (Function.update (star ξ) i x))∘conj := by
        funext x
        rw [ih,←Function.update_star]
        rfl
      rw [q,deriv_conj_conj]
      rfl
  have q : (fun w=>Collar.parameterDerivative I (fun ξ=>conj (f (conj w) (star ξ))) η)=
      conj∘(fun w=>Collar.parameterDerivative I (f w) (star η))∘conj := by
    funext w
    exact hp I (f (conj w)) η
  change iteratedDeriv j (fun w=>Collar.parameterDerivative I (fun ξ=>conj (f (conj w) (star ξ))) η) z=_
  rw [q,ISO.iterated_conjugated]
  rfl

theorem actual_noncollinear_conjugation (n : ℕ) (neg : Bool) (sheet : ℤ) (h B : ℂ) (hB : B.im≠0)
    (hu : ∀ q : ℝ,0<(h+B*(Angular.kernelSign neg-(Real.cos q:ℂ))).im) :
    noncollinearCoefficient n (conj h) (conj B) (chosenLog (-sheet) (conj B)) neg=
      conj (noncollinearCoefficient n h B (chosenLog sheet B) neg) := by
  rw [reflected_log sheet hB]
  unfold noncollinearCoefficient
  have s : conj (kernelSign neg)=kernelSign neg := by cases neg <;> simp [kernelSign]
  have E : (fun q : ℝ=>conj h+conj B*(kernelSign neg-(Real.cos q:ℂ)))=
      (fun q : ℝ=>conj (h+B*(kernelSign neg-(Real.cos q:ℂ)))) := by
    funext q
    simp only [map_add,map_mul,map_sub,conj_ofReal,s]
  rw [E]
  exact coefficient_upper_conjugated n (chosenLog sheet B) _ hu


end
end LinIsing.UISDC.Orientation
