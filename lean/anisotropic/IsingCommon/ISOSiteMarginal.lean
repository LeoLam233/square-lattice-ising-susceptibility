import IsingCommon.ISOTotalAngle

/-! The actual physical site coefficient as a one-dimensional Fourier
coefficient of its constrained-angle marginal (ISO 206–219). -/
namespace LinIsing.ISO

noncomputable section
open MeasureTheory Set Function
open scoped Topology BigOperators

def angularCharacter (b : ℤ) (θ : ℝ) : ℂ := anglePoint θ ^ b

theorem shifted_anglePoint (t : ℝ) : anglePoint ((t+2*Real.pi : ℝ):ℂ)=anglePoint (t:ℂ) := by
  unfold anglePoint
  push_cast
  rw [add_mul,Complex.exp_add,Complex.exp_two_pi_mul_I,mul_one]

theorem shifted_angleRoot (E : ℂ) (t : ℝ) : angleRoot E ((t+2*Real.pi:ℝ):ℂ)=angleRoot E (t:ℂ) := by
  unfold angleRoot
  push_cast
  rw [Complex.cos_add_two_pi]

theorem angularCharacter_continuous (b : ℤ) : Continuous (angularCharacter b) := by
  unfold angularCharacter
  exact Continuous.zpow₀ (by unfold anglePoint; fun_prop) b (fun _ => Or.inl (Complex.exp_ne_zero _))

theorem angularCharacter_periodic (b : ℤ) : Periodic (angularCharacter b) (2*Real.pi) := fun t =>
  congrArg (fun z : ℂ => z^b) (shifted_anglePoint t)

theorem fourierAngle_character {n : ℕ} (b : ℤ) (q : Fin n → ℝ) :
    anglePoint (fourierAngle b q) = angularCharacter b (∑ i,q i) := by
  unfold angularCharacter fourierAngle anglePoint
  rw [←Complex.exp_int_mul]
  congr 1
  push_cast
  ring

theorem siteBase_last_periodic {m : ℕ} (A : ℕ) (E : ℂ) (a : Fin m → ℝ) :
    Periodic (fun t => siteBase A E (Fin.snoc a t)) (2*Real.pi) := by
  intro t
  have hu (i : Fin (m+1)) : angleRoot E ((Fin.snoc (α:=fun _ : Fin (m+1) => ℝ) a (t+2*Real.pi) i : ℝ):ℂ)=angleRoot E ((Fin.snoc (α:=fun _ : Fin (m+1) => ℝ) a t i : ℝ):ℂ) := by
    cases i using Fin.lastCases with
    | last => simpa only [Fin.snoc_last] using shifted_angleRoot E t
    | cast j => simp
  have hz (i : Fin (m+1)) : anglePoint ((Fin.snoc (α:=fun _ : Fin (m+1) => ℝ) a (t+2*Real.pi) i : ℝ):ℂ)=anglePoint ((Fin.snoc (α:=fun _ : Fin (m+1) => ℝ) a t i : ℝ):ℂ) := by
    cases i using Fin.lastCases with
    | last => simpa only [Fin.snoc_last] using shifted_anglePoint t
    | cast j => simp
  unfold siteBase actualPairs
  simp_rw [hu,hz]

def siteMarginal (m A : ℕ) (E : ℂ) (θ : ℝ) : ℂ :=
  haarFactor (m+1) * ∫ a in angularCube m, siteBase A E (totalAngleSection a θ)

theorem siteMarginal_continuous {m A : ℕ} {E : ℂ} (hc : Continuous (siteBase (N:=m+1) A E)) :
    Continuous (siteMarginal m A E) := continuous_const.mul (totalAngleMarginal_continuous hc)

theorem siteMarginal_periodic (m A : ℕ) (E : ℂ) : Periodic (siteMarginal m A E) (2*Real.pi) := by
  intro θ
  unfold siteMarginal
  congr 1
  apply setIntegral_congr_fun (cube_compact m).measurableSet
  intro a _
  change siteBase A E (Fin.snoc a (θ+2*Real.pi-∑ i,a i))=siteBase A E (Fin.snoc a (θ-∑ i,a i))
  rw [show θ+2*Real.pi-∑ i,a i=(θ-∑ i,a i)+2*Real.pi by ring]
  exact siteBase_last_periodic A E a _

theorem siteCoefficient_eq_marginal {m : ℕ} (A : ℕ) (b : ℤ) (E : ℂ)
    (hc : Continuous (siteBase (N:=m+1) A E)) :
    siteCoefficient (m+1) A b E = (2*(Real.pi:ℂ))⁻¹ *
      ∫ θ in angleWindow, angularCharacter b θ * siteMarginal m A E θ := by
  let G := fun q : Fin (m+1) → ℝ => siteBase A E q*angularCharacter b (∑ i,q i)
  have hG : Continuous G := hc.mul ((angularCharacter_continuous b).comp (by fun_prop))
  have hp (a : Fin m → ℝ) : Periodic (fun t => G (Fin.snoc a t)) (2*Real.pi) := by
    intro t
    dsimp [G]
    have h : siteBase A E (Fin.snoc a (t+2*Real.pi))=siteBase A E (Fin.snoc a t) := siteBase_last_periodic A E a t
    rw [h]
    simp only [Fin.sum_univ_castSucc,Fin.snoc_castSucc,Fin.snoc_last]
    rw [←add_assoc]
    exact congrArg (fun z => siteBase A E (Fin.snoc a t)*z) (angularCharacter_periodic b _)
  have htr := physical_total_angle_integral G hG hp
  have hi (θ : ℝ) : (∫ a in angularCube m, G (totalAngleSection a θ)) =
      (∫ a in angularCube m, siteBase A E (totalAngleSection a θ))*angularCharacter b θ := by
    simp only [G,totalAngleSection_sum,integral_mul_const]
  simp_rw [hi] at htr
  rw [siteCoefficient_as_fourier]
  simp_rw [fourierAngle_character]
  change ((↑(m+1).factorial:ℂ)*(2*(Real.pi:ℂ))^(m+1))⁻¹ * (∫ q in angularCube (m+1), G q)=_
  rw [htr]
  have hmove (θ : ℝ) : angularCharacter b θ*siteMarginal m A E θ =
      haarFactor (m+1)*((∫ a in angularCube m, siteBase A E (totalAngleSection a θ))*angularCharacter b θ) := by
    unfold siteMarginal
    ring
  simp_rw [hmove]
  rw [integral_const_mul,←mul_assoc]
  congr 1
  unfold haarFactor
  simp only [Nat.add_sub_cancel,pow_succ]
  field_simp

end
end LinIsing.ISO
