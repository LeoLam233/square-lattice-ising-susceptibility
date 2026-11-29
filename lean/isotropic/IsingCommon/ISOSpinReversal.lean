import IsingCommon.ISOPhysical

/-! Source 61–75. Spin reversal preserves every zero-field two-point
function when the exterior spins are switched from all plus to all minus.
The connected lattice sum includes the origin in both pure phases. -/
namespace LinIsing.ISO
noncomputable section
open Set Filter
open scoped Topology BigOperators

def spinFlip (R : ℕ) : Spins R ≃ Spins R where
  toFun η i := !(η i)
  invFun η i := !(η i)
  left_inv η := by funext i; simp
  right_inv η := by funext i; simp

def minusSpin {R : ℕ} (η : Spins R) (z : Site) : ℝ :=
  if h : z∈box R then if η ⟨z,h⟩ then 1 else -1 else -1

def minusBond {R : ℕ} (η : Spins R) (z w : Site) : ℝ :=
  if z∈box R ∨ w∈box R then minusSpin η z*minusSpin η w else 0

def minusBondSum {R : ℕ} (η : Spins R) : ℝ :=
  ∑ z∈box (R+1),(minusBond η z (rightNeighbor z)+minusBond η z (upNeighbor z))

def minusGibbsMean (R : ℕ) (K H : ℝ) (O : Spins R → ℝ) : ℝ :=
  (∑ η : Spins R,O η*Real.exp (K*minusBondSum η+H*∑ z∈box R,minusSpin η z))/
    (∑ η : Spins R,Real.exp (K*minusBondSum η+H*∑ z∈box R,minusSpin η z))

theorem minus_spin_reversed {R : ℕ} (η : Spins R) (z : Site) : minusSpin (spinFlip R η) z= -plusSpin η z := by
  by_cases h : z∈box R
  · cases hb : η ⟨z,h⟩ <;> simp [minusSpin,plusSpin,spinFlip,h,hb]
  · simp [minusSpin,plusSpin,h]

theorem minus_bond_reversed {R : ℕ} (η : Spins R) (z w : Site) :
    minusBond (spinFlip R η) z w=bondTerm η z w := by simp [minusBond,bondTerm,minus_spin_reversed]

theorem minus_gibbs_flip (R : ℕ) (K H : ℝ) (O : Spins R → ℝ) :
    minusGibbsMean R K H O=gibbsMean R K (-H) (fun η => O (spinFlip R η)) := by
  let d := fun η : Spins R => Real.exp (K*minusBondSum η+H*∑ z∈box R,minusSpin η z)
  have hd (η : Spins R) : d (spinFlip R η)=Real.exp (K*bondSum η+(-H)*spinSum η) := by
    simp [d,minusBondSum,minus_bond_reversed,minus_spin_reversed,bondSum,spinSum]
  change (∑ η,O η*d η)/(∑ η,d η)=_
  rw [←(spinFlip R).sum_comp (fun η => O η*d η),←(spinFlip R).sum_comp d]
  simp only [hd,gibbsMean]

def finiteMinusMagnetization (J s H : ℝ) (R : ℕ) : ℝ :=
  minusGibbsMean R (reducedCoupling s) (realBeta J s*H) (fun η => minusSpin η (0,0))

theorem finite_minus_magnetization (J s H : ℝ) (R : ℕ) :
    finiteMinusMagnetization J s H R= -finiteMagnetization J s (-H) R := by
  simp [finiteMinusMagnetization,finiteMagnetization,minus_gibbs_flip,minus_spin_reversed,gibbsMean,neg_div]

theorem zero_magnetization_square_limit {J s M : ℝ} (h : Tendsto (finiteMagnetization J s 0) atTop (𝓝 M)) :
    Tendsto (fun R => (finiteMinusMagnetization J s 0 R)^2) atTop (𝓝 (M^2)) := by
  simpa [finite_minus_magnetization] using h.pow 2

def finiteMinusPair (s : ℝ) (z : Site) (R : ℕ) : ℝ :=
  minusGibbsMean R (reducedCoupling s) 0 (fun η => minusSpin η (0,0)*minusSpin η z)

theorem zero_field_pair_pure_phases (s : ℝ) (z : Site) : finiteMinusPair s z=finitePair s z := by
  funext R
  simp [finiteMinusPair,finitePair,minus_gibbs_flip,minus_spin_reversed]

theorem ordered_minus_connected_sum (s : ℝ) :
    (∑' z : Site,(limUnder atTop (finiteMinusPair s z)-magnetizationSquared .low s))=realSusceptibility .low s := by
  simp only [zero_field_pair_pure_phases,realSusceptibility,realConnected,infinitePair]

end
end LinIsing.ISO
