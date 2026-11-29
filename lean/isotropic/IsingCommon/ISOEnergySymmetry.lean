import IsingCommon.ISOResonanceAssembly
import IsingCommon.ISOReflection

/-! Both sides and both signs of the slit, from the actual angular
integrals and the original fixed-parity sum. -/
namespace LinIsing.ISO
noncomputable section
open Set Filter Complex
open scoped Topology BigOperators ComplexConjugate
open MeasureTheory

theorem slit_conj {E : ℂ} (hE : E∈slitEnergySet) : conj E∈slitEnergySet := by
  simpa only [slitEnergySet,mem_ofPred_eq,Complex.conj_im,Complex.conj_re,neg_ne_zero] using hE

theorem physical_angle_root_conj {E : ℂ} (hE : E∈slitEnergySet) (q : ℝ) :
    angleRoot (conj E) q=conj (angleRoot E q) := by
  have hs := diskRoot_spec (energy_angle_offSegment hE q)
  have hd := congrArg (starRingEnd ℂ) hs.1
  have hz : solvesDispersion (conj E-(Real.cos q:ℂ)) (conj (diskRoot (E-(Real.cos q:ℂ)))) := by
    change _^2-2*_*_+1=0
    simpa only [map_add,map_sub,map_mul,map_pow,map_ofNat,map_one,map_zero,Complex.conj_ofReal] using hd
  simp only [angleRoot,←Complex.ofReal_cos]
  exact diskRoot_unique (energy_angle_offSegment (slit_conj hE) q) hz (by simpa using hs.2)

theorem anglePoint_conj_real (q : ℝ) : conj (anglePoint (q:ℂ))=(anglePoint (q:ℂ))⁻¹ := by
  simp only [anglePoint,←Complex.exp_conj,map_mul,Complex.conj_ofReal,Complex.conj_I,mul_neg,Complex.exp_neg]

theorem physical_pairs_conj {n : ℕ} (q : Fin n → ℝ) {E : ℂ} (hE : E∈slitEnergySet) :
    conj (actualPairs (fun i => angleRoot E (q i)) (fun i => (q i:ℂ)))=
      actualPairs (fun i => angleRoot (conj E) (q i)) (fun i => (q i:ℂ)) := by
  have hp (i j : Fin n) : conj (pairSquared (angleRoot E (q i)) (angleRoot E (q j)) (anglePoint (q i)) (anglePoint (q j)))=
      pairSquared (angleRoot (conj E) (q i)) (angleRoot (conj E) (q j)) (anglePoint (q i)) (anglePoint (q j)) := by
    rw [physical_angle_root_conj hE,physical_angle_root_conj hE]
    simpa only [pairSquared,map_mul,map_div₀,map_neg,map_sub,map_one,map_pow,anglePoint_conj_real] using!
      (pairSquared_reciprocal_angles (conj (angleRoot E (q i))) (conj (angleRoot E (q j)))
        (Complex.exp_ne_zero ((q i:ℂ)*I)) (Complex.exp_ne_zero ((q j:ℂ)*I)))
  unfold actualPairs pairProduct
  simp only [map_prod,hp]

theorem physical_particle_conj (σ : Sign) (n : ℕ) {E : ℂ} (hE : E∈slitEnergySet) :
    particleCoefficient σ n (conj E)=conj (particleCoefficient σ n E) := by
  cases n with
  | zero => simp [particleCoefficient]
  | succ m =>
    have hs : conj (signValue σ)=signValue σ := by cases σ <;> simp [signValue]
    have hh : conj (haarFactor (m+1))=haarFactor (m+1) := by simp [haarFactor,map_ofNat]
    simp only [particleCoefficient,map_mul,hh,←integral_conj]
    congr 1
    apply setIntegral_congr_fun (cube_compact m).measurableSet
    intro a _
    let q := constrainedAngles σ a
    have hb (i : Fin (m+1)) : conj (oneBody (angleRoot E (q i)))=oneBody (angleRoot (conj E) (q i)) := by
      simp only [oneBody,map_div₀,map_mul,map_sub,map_ofNat,map_one,map_pow,physical_angle_root_conj hE]
    change bulkDensity σ (fun i => angleRoot (conj E) (q i)) (fun i => (q i:ℂ))=
      conj (bulkDensity σ (fun i => angleRoot E (q i)) (fun i => (q i:ℂ)))
    simp only [bulkDensity,map_mul,map_div₀,map_add,map_sub,map_one,map_prod,hs,hb,physical_pairs_conj q hE,←physical_angle_root_conj hE]

theorem full_energy_conj (p : Phase) (σ : Sign) {E : ℂ} (hE : E∈slitEnergySet) :
    fullEnergy p σ (conj E)=conj (fullEnergy p σ E) := by
  unfold fullEnergy
  rw [Complex.conj_tsum]
  exact tsum_congr (fun m => physical_particle_conj σ _ hE)

def temperatureCharacter : Phase → Sign
  | .high => .minus
  | .low => .plus

theorem fixed_phase_character (p : Phase) (m : ℕ) : parityCharacter (particleNumber p m)=temperatureCharacter p := by
  cases p with
  | high => simp [particleNumber,parityCharacter,temperatureCharacter]
  | low => simp [particleNumber,parityCharacter,temperatureCharacter]

theorem full_energy_reflection (p : Phase) {E : ℂ} (hE : E∈slitEnergySet) :
    fullEnergy p .plus (-E)=signValue (temperatureCharacter p)*fullEnergy p (temperatureCharacter p) E := by
  unfold fullEnergy
  rw [←tsum_mul_left]
  apply tsum_congr
  intro m
  rw [particle_reflection _ hE,←parityCharacter_value,fixed_phase_character]

end
end LinIsing.ISO
