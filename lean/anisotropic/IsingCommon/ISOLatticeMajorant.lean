import IsingCommon.ISOParticleSum
import IsingCommon.ISOGeometricFlux
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-! Absolute summability in all lattice and particle variables of the
specific max-coordinate envelope in ISO 201–205. -/
namespace LinIsing.ISO

noncomputable section
open scoped BigOperators

theorem max_decay_dominated {ρ : ℝ} (hρ : 0 ≤ ρ) (h1 : ρ≤1) {n : ℕ} (hn : 0<n) (a b : ℕ) :
    ρ^(n*max a b) ≤ (Real.sqrt ρ)^a*(Real.sqrt ρ)^b := by
  have hsr : Real.sqrt ρ≤1 := by simpa using Real.sqrt_le_sqrt h1
  have hmax : max a b ≤ n*max a b := Nat.le_mul_of_pos_left _ hn
  have hab : a+b≤max a b+max a b := Nat.add_le_add (le_max_left _ _) (le_max_right _ _)
  conv_lhs => rw [←Real.sq_sqrt hρ,←pow_mul]
  rw [←pow_add]
  exact pow_le_pow_of_le_one (Real.sqrt_nonneg _) hsr (by omega)

theorem site_particle_envelope_summable (ord : ℕ → ℕ) (hp : ∀ k, 0<ord k) (hinj : Function.Injective ord)
    {ρ C : ℝ} (hρ : 0≤ρ) (h1 : ρ<1) (hC : 0≤C) :
    Summable (fun x : ℕ × (ℤ × ℤ) =>
      ((C*(ord x.1:ℝ)^(3/4:ℝ))^(ord x.1)/(Nat.factorial (ord x.1):ℝ)) *
        ρ^(ord x.1*max x.2.1.natAbs x.2.2.natAbs)) := by
  let f := fun k : ℕ => (C*(ord k:ℝ)^(3/4:ℝ))^(ord k)/(Nat.factorial (ord k):ℝ)
  let g := fun a : ℤ => (Real.sqrt ρ)^a.natAbs
  have hf : Summable f := (particle_majorant_summable C).comp_injective hinj
  have hf0 (k) : 0 ≤ f k := by dsimp [f]; positivity
  have hg : Summable g := two_sided_geometric_summable (Real.sqrt_nonneg _) (by simpa using (Real.sqrt_lt_sqrt hρ h1))
  have hg0 (a) : 0 ≤ g a := pow_nonneg (Real.sqrt_nonneg _) _
  have hgg : Summable (fun x : ℤ × ℤ => g x.1*g x.2) := hg.mul_of_nonneg hg hg0 hg0
  have hdom : Summable (fun x : ℕ × (ℤ × ℤ) => f x.1*(g x.2.1*g x.2.2)) :=
    hf.mul_of_nonneg hgg hf0 (fun _ => mul_nonneg (hg0 _) (hg0 _))
  apply hdom.of_nonneg_of_le
  · intro x
    exact mul_nonneg (hf0 x.1) (pow_nonneg hρ _)
  · intro x
    exact mul_le_mul_of_nonneg_left (max_decay_dominated hρ h1.le (hp x.1) _ _) (hf0 _)

theorem physical_order_envelope_summable (p : Phase) {ρ C : ℝ} (hρ : 0≤ρ) (h1 : ρ<1) (hC : 0≤C) :
    Summable (fun x : ℕ × (ℤ × ℤ) =>
      ((C*(particleNumber p x.1:ℝ)^(3/4:ℝ))^(particleNumber p x.1)/(Nat.factorial (particleNumber p x.1):ℝ)) *
        ρ^(particleNumber p x.1*max x.2.1.natAbs x.2.2.natAbs)) := by
  apply site_particle_envelope_summable _ _ _ hρ h1 hC
  · intro k
    cases p <;> simp [particleNumber]
  · intro a b h
    cases p <;> simpa [particleNumber] using h

end
end LinIsing.ISO
