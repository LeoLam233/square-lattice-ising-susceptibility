import IsingCommon.UISDCEqualProofDiagonalAllAngles

/-! UISDC 2013–2081 and 2098–2100. Genuine C^k obstruction in the
two-real-dimensional physical variable and all angular mesh bounds. -/
namespace LinIsing.UISDC.Radial.Diagonal
noncomputable section
open Set Filter Complex Metric Asymptotics ISO EqualRatio Arithmetic Chart Targets
open IsingManuscript.UISDC
open scoped Topology ContDiff
set_option maxHeartbeats 1400000

theorem physical_radial_obstruction (high : Bool) {ζ : ℂ} (hnorm : ‖ζ‖=1) {k : ℕ} {ν : ℝ} (hν : 0<ν)
    {B : ℂ} (hB : B≠0)
    (hlim : Tendsto (fun t : ℝ => (t^ν:ℝ)*iteratedDeriv k (exteriorFullPath high ζ) t) (𝓝[>] 0) (𝓝 B)) :
    blockedRealGerm high (scalarRoot high ζ) k := by
  rintro ⟨G,hG,he⟩
  let S:=fun z => scalarRoot high (outward ζ z)
  have h₀ : ζ≠0:=norm_pos_iff.mp (by rw [hnorm];norm_num)
  have hS : AnalyticAt ℂ S 0:=by
    have H : AnalyticAt ℂ (outward ζ) 0:=(analyticAt_const.add analyticAt_id).mul analyticAt_const
    cases high
    · exact H
    · exact H.inv (by simp [outward,h₀])
  have hS₀ : S 0=scalarRoot high ζ:=by simp [S,outward]
  have hc : ContDiffAt ℝ k (fun t : ℝ => S (t:ℂ)) 0:=
    (hS.contDiffAt.restrict_scalars ℝ).comp_of_eq (f:=fun t : ℝ => (t:ℂ)) 0
      Complex.ofRealCLM.contDiff.contDiffAt (by simp) (by simp)
  have H : ContDiffAt ℝ k (fun t : ℝ => G (S (t:ℂ))) 0:=
    hG.comp_of_eq 0 hc (by simp) (by simpa only [ofReal_zero] using hS₀)
  have inside {t : ℝ} (ht : 0<t) : S (t:ℂ)∈scalarDomain (physicalPhaseLong high) ∧
      exteriorFullPath high ζ t=isoReduced (physicalPhaseLong high) (S (t:ℂ)):=by
    let u:=outward ζ (t:ℂ)
    have hn : 1<‖u‖:=by
      rw [show u=(1+(t:ℂ))*ζ from rfl,norm_mul,hnorm,mul_one,←ofReal_one,←ofReal_add,Complex.norm_real,
        Real.norm_of_nonneg (by linarith : 0≤1+t)];linarith
    have hu:=norm_pos_iff.mp (zero_lt_one.trans hn)
    have hform:=exterior_normalization high hu
    cases high
    · exact ⟨hn,hform⟩
    · refine ⟨?_,hform⟩;change ‖u⁻¹‖<1;rw [norm_inv];exact (inv_lt_one₀ (zero_lt_one.trans hn)).mpr hn
  have hmap : Tendsto (fun t : ℝ => S (t:ℂ)) (𝓝[>] 0) (𝓝[scalarDomain (physicalPhaseLong high)] (scalarRoot high ζ)):=by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,Filter.eventually_of_mem self_mem_nhdsWithin (fun _ ht => (inside ht).1)⟩
    rw [←hS₀]
    exact hS.continuousAt.tendsto.comp (by simpa only [ofReal_zero] using (continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds)
  have hb:=right_germ_top_bounded H (f:=exteriorFullPath high ζ) (by
    filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ)),hmap.eventually he] with t ht eq
    exact (inside ht).2.trans eq.symm)
  have H0:=(normalized_radial_bound hb (fun t => (t^ν)⁻¹)).trans_tendsto
    (show Tendsto (fun t : ℝ => 1/(t^ν)⁻¹) (𝓝[>] 0) (𝓝 0) by simpa using positive_power_tends_zero hν)
  exact hB (tendsto_nhds_unique hlim (by simpa only [ofReal_inv,div_inv_eq_mul,mul_comm] using H0))

theorem primitive_physical_obstruction {d : ℕ} {s : ℂ} (high : Bool) (hd : 5≤d) (hd6 : d≠6)
    (ho : high=true→Odd d) (hs : IsPrimitiveRoot s d) : blockedRealGerm high s (diagonalOrder (firstNumber high d)) := by
  let ζ:=scalarRoot high s
  have hζ : IsPrimitiveRoot ζ d:=by cases high;exact hs;exact hs.inv
  have hr : scalarRoot high ζ=s:=by cases high <;> simp [scalarRoot,ζ]
  obtain ⟨_,B,_,hB,_,hlim⟩:=all_primitive_scaled_jets high hd hd6 ho hζ
  rw [←hr]
  exact physical_radial_obstruction high (Complex.norm_eq_one_of_pow_eq_one hζ.pow_eq_one (by omega))
    (show 0<(if high then (1:ℝ) else 1/2) by cases high <;> norm_num) hB hlim

theorem physical_prime_power_HT {m : ℕ} (hm : 2≤m) {ell : ℝ} (hell : 4*Real.pi/(3^m:ℕ)<ell) (a : ℝ) :
    ∃ θ∈Ioo a (a+ell),blockedRealGerm true (unitAngle θ) (diagonalOrder (3^m)) := by
  obtain ⟨l,hl,hr,hp⟩:=every_arc_prime_power_grid (p:=3) Nat.prime_three (by omega : 0<m) hell a
  have hn : 5≤3^m:=by have H:=Nat.pow_le_pow_right (by decide : 0<3) hm;norm_num at H;omega
  have ho : Odd (3^m):=(by decide : Odd 3).pow
  refine ⟨integerGridAngle (3^m) l,⟨hl,hr⟩,?_⟩
  rw [integerGridRoot_exp] at hp
  exact primitive_physical_obstruction true hn (by intro h;rw [h] at ho;norm_num at ho) (fun _ => ho) hp

theorem physical_prime_power_LT {m : ℕ} (hm : 3≤m) {ell : ℝ} (hell : 4*Real.pi/(2^m:ℕ)<ell) (a : ℝ) :
    ∃ θ∈Ioo a (a+ell),blockedRealGerm false (unitAngle θ) (diagonalOrder (2^m)) := by
  obtain ⟨l,hl,hr,hp⟩:=every_arc_prime_power_grid (p:=2) Nat.prime_two (by omega : 0<m) hell a
  have hn : 8≤2^m:=by have H:=Nat.pow_le_pow_right (by decide : 0<2) hm;norm_num at H;omega
  have he : Even (2^m):=(by decide : Even 2).pow_of_ne_zero (by omega)
  refine ⟨integerGridAngle (2^m) l,⟨hl,hr⟩,?_⟩
  rw [integerGridRoot_exp] at hp
  simpa only [unitAngle,firstNumber,Bool.false_eq_true,ite_false,even_lcm_two he] using
    primitive_physical_obstruction false (by omega) (by omega) (by simp) hp

theorem manuscript_explicit_arc_orders {ell : ℝ} (hell : 0<ell) :
    (∃ k : ℕ,(k:ℝ)≤(max 81 (144*Real.pi^2/ell^2)-1)/2 ∧
      ∀ a : ℝ,∃ θ∈Ioo a (a+ell),blockedRealGerm true (unitAngle θ) k) ∧
    (∃ k : ℕ,(k:ℝ)≤max 32 (32*Real.pi^2/ell^2)-1 ∧
      ∀ a : ℝ,∃ θ∈Ioo a (a+ell),blockedRealGerm false (unitAngle θ) k) := by
  obtain ⟨m,hm,he,hb⟩:=exists_high_prime_power_budget hell
  obtain ⟨v,hv,hf,hc⟩:=exists_low_prime_power_budget hell
  exact ⟨⟨_,hb,physical_prime_power_HT hm he⟩,⟨_,hc,physical_prime_power_LT hv hf⟩⟩

theorem manuscript_asymptotic_arc_orders (high : Bool) {η : ℝ} (hη : 0<η) :
    ∃ δ : ℝ,0<δ ∧ ∀ ell∈Ioo 0 δ,∀ a : ℝ,∃ k : ℕ,∃ θ∈Ioo a (a+ell),
      (k:ℝ)≤(8*Real.pi^2+η)/ell^2 ∧ blockedRealGerm high (unitAngle θ) k := by
  cases high
  · obtain ⟨δ,hδ,H⟩:=every_short_arc_low_admissible hη
    refine ⟨δ,hδ,fun ell hell a => ?_⟩
    obtain ⟨d,θ,hd,hd6,hl,hr,hp,hk⟩:=H ell hell a
    exact ⟨_,θ,⟨hl,hr⟩,hk,primitive_physical_obstruction false hd hd6 (by simp) hp⟩
  · obtain ⟨δ,hδ,H⟩:=every_short_arc_high_admissible hη
    refine ⟨δ,hδ,fun ell hell a => ?_⟩
    obtain ⟨d,θ,hd,ho,hl,hr,hp,hk⟩:=H ell hell a
    exact ⟨_,θ,⟨hl,hr⟩,hk,primitive_physical_obstruction true hd (by intro h;rw [h] at ho;norm_num at ho) (fun _ => ho) hp⟩

theorem fixed_prime_order {p d : ℕ} (hp : p.Prime) (hd : d∣2*p) (hd₁ : d≠1) (hd₂ : d≠2) : d=p ∨ d=2*p := by
  by_cases hh : p∣d
  · obtain ⟨v,rfl⟩:=hh
    have hv : v∣2:=(Nat.mul_dvd_mul_iff_left hp.pos).mp (by simpa only [mul_comm 2 p] using hd)
    rcases (Nat.dvd_prime Nat.prime_two).mp hv with h|h
    · exact Or.inl (by rw [h,mul_one])
    · exact Or.inr (by rw [h,mul_comm])
  · have hc:=(hp.coprime_iff_not_dvd.mpr hh).symm
    rcases (Nat.dvd_prime Nat.prime_two).mp (hc.dvd_mul_right.mp hd) with h|h
    · exact (hd₁ h).elim
    · exact (hd₂ h).elim

theorem fixed_prime_diagonal_arc {p : ℕ} (hp : p.Prime) (hp5 : 5≤p) {ell : ℝ}
    (hell : 2*Real.pi/p<ell) (a : ℝ) :
    ∃ θ∈Ioo a (a+ell),blockedRealGerm false (unitAngle θ) (2*p^2-1) := by
  have hlen : 4*Real.pi/(2*p:ℕ)<ell:=by
    push_cast;convert hell using 1;ring
  obtain ⟨l,hl,hr,hpow,h₁,h₂⟩:=every_arc_even_grid (by omega : 2≤p) hlen a
  obtain ⟨d,_,hd⟩:=IsPrimitiveRoot.exists_pos hpow (by omega : 2*p≠0)
  have hdiv:=(hd.pow_eq_one_iff_dvd (2*p)).mp hpow
  have hd₁ : d≠1:=by intro h;rw [h] at hd;exact h₁ (by simpa using hd.pow_eq_one)
  have hd₂ : d≠2:=by
    intro h;rw [h] at hd;rcases sq_eq_one_iff.mp hd.pow_eq_one with hh|hh;exact h₁ hh;exact h₂ hh
  have hcases:=fixed_prime_order hp hdiv hd₁ hd₂
  have hod:=hp.odd_of_ne_two (by omega)
  have hgeom : 5≤d ∧ d≠6 ∧ firstNumber false d=2*p:=by
    rcases hcases with rfl|rfl
    · exact ⟨hp5,by intro h;rw [h] at hod;norm_num at hod,odd_lcm_two hod⟩
    · exact ⟨by omega,by omega,even_lcm_two (even_two_mul _)⟩
  have horder : diagonalOrder (2*p)=2*p^2-1:=by
    unfold diagonalOrder
    rw [show (2*p)^2=4*p^2 from by ring]
    omega
  refine ⟨integerGridAngle (2*p) l,⟨hl,hr⟩,?_⟩
  rw [integerGridRoot_exp] at hd
  simpa only [unitAngle,hgeom.2.2,horder] using primitive_physical_obstruction false hgeom.1 hgeom.2.1 (by simp) hd

end
end LinIsing.UISDC.Radial.Diagonal
