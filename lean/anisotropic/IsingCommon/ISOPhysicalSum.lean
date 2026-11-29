import IsingCommon.ISOSiteAnalytic
import IsingCommon.ISOSiteMajorant
import IsingCommon.ISOLatticeMajorant
import IsingCommon.ISOLatticeReconstruction

/-! Absolute lattice and particle summation of the actual finite-box
statistical observables, using precisely the cited real site expansion
and the true contour/Fourier result of ISO 183–220. -/
namespace LinIsing.ISO

noncomputable section
open Filter Set
open scoped Topology BigOperators

theorem physical_site_max_bound {L : Set ℂ} (hL : IsCompact L) (hsl : L⊆slitEnergySet) :
    ∃ ρ C : ℝ, 0<ρ ∧ ρ<1 ∧ 0<C ∧ ∀ E∈L, ∀ (n : ℕ) (a b : ℤ),
      ‖siteCoefficient n a.natAbs b E‖≤ ((C*(n:ℝ)^(3/4:ℝ))^n/(n.factorial:ℝ))*ρ^(n*max a.natAbs b.natAbs) := by
  obtain ⟨ρ,C,hρ,h1,hC,hb⟩ := compact_site_first_bound hL (fun E hE => hsl hE)
  refine ⟨ρ,C,hρ,h1,hC,?_⟩
  intro E hE n a b
  by_cases h : b.natAbs≤a.natAbs
  · rw [max_eq_left h]
    exact (hb E hE n a.natAbs b).trans_eq (by ring)
  · rw [max_eq_right (le_of_not_ge h),site_abs_second n a.natAbs b,physical_site_interchange n a.natAbs b.natAbs (hsl hE)]
    exact (hb E hE n b.natAbs a.natAbs).trans_eq (by ring)

theorem physical_order_site_absolute (ord : ℕ → ℕ) (hp : ∀ k,0<ord k) (hi : Function.Injective ord)
    {E : ℂ} (hE : E∈slitEnergySet) :
    Summable (fun x : ℕ × Site => ‖siteCoefficient (ord x.1) x.2.1.natAbs x.2.2 E‖) := by
  obtain ⟨ρ,C,hρ,h1,hC,hb⟩ := physical_site_max_bound (L:={E}) isCompact_singleton (singleton_subset_iff.mpr hE)
  apply (site_particle_envelope_summable ord hp hi hρ.le h1 hC.le).of_nonneg_of_le (fun _ => norm_nonneg _)
  exact fun x => hb E (mem_singleton E) _ _ _

theorem actual_particle_site_sum (n : ℕ) (hn : 0<n) (σ : Sign) {E : ℂ} (hE : E∈slitEnergySet) :
    HasSum (fun z : Site => signValue σ^(z.1+z.2)*siteCoefficient n z.1.natAbs z.2 E) (particleCoefficient σ n E) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  exact physical_particle_of_site_summable hE σ
    ((physical_order_site_absolute Nat.succ Nat.zero_lt_succ Nat.succ_injective hE).prod_factor m)

theorem physical_phase_order_positive (p : Phase) (k : ℕ) : 0<particleNumber p k := by
  cases p <;> simp [particleNumber]

theorem physical_phase_order_injective (p : Phase) : Function.Injective (particleNumber p) := by
  intro k l h
  cases p <;> simpa [particleNumber] using h

theorem physical_reduced_identification : ReducedIdentificationContract := by
  intro hpub p s hs
  let ε := energy (s:ℂ)
  let c := prefactor p (s:ℂ)
  have hE : ε∈slitEnergySet := by
    have he : ε=((s+s⁻¹:ℝ):ℂ) := by simp [ε,energy]
    rw [he]
    exact Or.inr ((energy_real_gt_two hs).trans_le (le_abs_self _))
  let f := fun x : ℕ × Site => c*siteCoefficient (particleNumber p x.1) x.2.1.natAbs x.2.2 ε
  have habs := physical_order_site_absolute (particleNumber p) (physical_phase_order_positive p) (physical_phase_order_injective p) hE
  have hf : Summable f := habs.of_norm.mul_left c
  have ho (k : ℕ) : HasSum (fun z : Site => f (k,z)) (c*particleCoefficient .plus (particleNumber p k) ε) := by
    have h := (actual_particle_site_sum _ (physical_phase_order_positive p k) .plus hE).mul_left c
    simpa [f,signValue] using h
  have hz (z : Site) : HasSum (fun k => f (k,z)) (realConnected p s z:ℂ) := physical_fourier_site_input hpub p s hs z
  have h1 := hf.hasSum.prod_fiberwise ho
  have hswap : HasSum (fun x : Site × ℕ => f (x.2,x.1)) (∑' x,f x) :=
    (Equiv.prodComm Site ℕ).hasSum_iff.mpr hf.hasSum
  have h2 := hswap.prod_fiberwise hz
  have hsum : Summable (realConnected p s) := Complex.summable_ofReal.mp h2.summable
  refine ⟨hsum,?_⟩
  have hpos : 0<s := by cases p with
    | high => exact hs.1
    | low => exact zero_lt_one.trans hs
  have hne : (s:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hpos.ne'
  rw [realSusceptibility,Complex.ofReal_tsum,reduced,ite_eq_right (fun h => hne h.2)]
  change _=c*∑' k,particleCoefficient .plus (particleNumber p k) ε
  rw [←tsum_mul_left,h2.tsum_eq,h1.tsum_eq]

theorem highBeta_real_physical (J : ℝ) {s : ℝ} (hs : 0<s) : highBeta J (s:ℂ)=(realBeta J s:ℂ) := by
  have hsq : 0≤1+s^2 := by positivity
  have hroot : (1+(s:ℂ)^2)^(2⁻¹:ℂ)=((Real.sqrt (1+s^2):ℝ):ℂ) := by
    rw [Real.sqrt_eq_rpow,Complex.ofReal_cpow hsq]
    push_cast
    norm_num
  unfold highBeta realBeta Real.arsinh
  rw [hroot,Complex.ofReal_div,Complex.ofReal_log (by positivity)]
  push_cast
  rfl

theorem physical_field_identification : FieldIdentificationContract := by
  intro hsite hfield J hJ p s hs
  have hid := (physical_reduced_identification hsite p s hs).2
  have hpos : 0<s := by cases p with
    | high => exact hs.1
    | low => exact zero_lt_one.trans hs
  rw [highBeta_real_physical J hpos,←hid,←Complex.ofReal_mul]
  apply congrArg (fun x : ℝ => (x:ℂ))
  cases p with
  | high => exact (hfield J hJ .high s hs).2.deriv
  | low => exact (hfield J hJ .low s hs).2.derivWithin (uniqueDiffOn_Ici 0 0 (by simp))

end
end LinIsing.ISO
