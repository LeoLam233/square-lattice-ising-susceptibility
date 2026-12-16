import IsingCommon.RealPlaneLimit

/-! An unconditional real-axis form-factor theorem for the manuscript's
literal ZMod rectangles, including the low-temperature vacuum exactly once. -/
namespace LinIsing.UISDC.RealSpin
noncomputable section
open Curve Spin RealPlane External Mesh Filter MeasureTheory
open scoped BigOperators Topology
variable {q : Phase} {x y : ℝ}

namespace Particles

theorem zero_particle (x y : ℝ) (v : ℤ × ℤ) : publishedSiteParticle x y v 0 = 1 := by
  simp only [publishedSiteParticle,Nat.cast_zero,zero_div,show Real.rpow (realB x y) 0=1 from
      Real.rpow_zero _,Nat.factorial_zero,Nat.cast_one,pow_zero,mul_one,div_one,
    Finset.univ_eq_empty,Finset.prod_empty,Finset.sum_empty,one_pow,mul_zero,Real.cos_zero,
    setIntegral_const,InteriorSite.cube_measure_real,one_smul]

theorem vacuum (q : Phase) (x y : ℝ) (v : ℤ × ℤ) :
    continuum q x y v 0 = realSquaredMagnetization q (realP x y) := by
  cases q <;> simp [continuum,parity,zero_particle,realSquaredMagnetization,realPrefix,inv_pow]

theorem active (q : Phase) (d : ℕ) :
    d ∈ Set.range (particleIndex q) ↔ d ≠ 0 ∧ parity q d := by
  cases q <;> simp only [Set.mem_range,particleIndex,parity,Nat.odd_iff,Nat.even_iff]
  · constructor
    · rintro ⟨k,rfl⟩;omega
    · rintro ⟨hd,hp⟩; exact ⟨(d-1)/2,by omega⟩
  · constructor
    · rintro ⟨k,rfl⟩;omega
    · rintro ⟨hd,hp⟩; exact ⟨(d-2)/2,by omega⟩

theorem positive_series (h : realPhase q x y) (v : ℤ × ℤ) :
    HasSum (fun k => realPrefix q (realP x y) * publishedSiteParticle x y v (particleIndex q k))
      (planePair x y v - realSquaredMagnetization q (realP x y)) := by
  let g (d : ℕ) := continuum q x y v d - if d=0 then continuum q x y v 0 else 0
  have hs : HasSum g (planePair x y v - continuum q x y v 0) :=
    (plane_series h v).2.sub (hasSum_ite_eq 0 _)
  have hz (d : ℕ) (hd : d ∉ Set.range (particleIndex q)) : g d = 0 := by
    by_cases e : d=0
    · simp [e,g]
    have p : ¬ parity q d := fun z => hd ((active q d).mpr ⟨e,z⟩)
    simp [g,continuum,e,p]
  have s := ((Gibbs.particle_injective q).hasSum_iff hz).mpr hs
  have f : (g ∘ particleIndex q) = fun k =>
      realPrefix q (realP x y) * publishedSiteParticle x y v (particleIndex q k) := by
    funext k
    obtain ⟨e,p⟩ := (active q _).mp (Set.mem_range_self (f:=particleIndex q) k)
    simp [g,continuum,e,p]
  rwa [f,vacuum] at s

end Particles

theorem real_plane_expansion (q : Phase) (x y : ℝ) (h : realPhase q x y) :
    PlaneFormFactorsAt q x y :=
  fun v => ⟨first_limit h v,(Particles.plane_series h v).1,Particles.positive_series h v⟩

theorem scalar_expansion : ScalarExpansion :=
  fun _ _ _ h v => ⟨first_limit h v, (Particles.plane_series h v).1,
    (Particles.positive_series h v).tendsto_sum_nat⟩

theorem real_spin_identification : publishedONGP := physical_seed scalar_expansion

end
end LinIsing.UISDC.RealSpin
