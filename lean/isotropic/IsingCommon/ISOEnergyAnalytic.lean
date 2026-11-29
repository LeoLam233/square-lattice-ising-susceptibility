import IsingCommon.ISOPhysicalSum
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-! Normal convergence of the actual signed lattice-particle expansion
on every compact subset of the slit energy plane (ISO 201–221). -/
namespace LinIsing.ISO

noncomputable section
open Set Metric Filter
open scoped Topology BigOperators

def signedSite (p : Phase) (σ : Sign) (x : ℕ × Site) (E : ℂ) : ℂ :=
  signValue σ^(x.2.1+x.2.2) * siteCoefficient (particleNumber p x.1) x.2.1.natAbs x.2.2 E

theorem norm_signedSite (p : Phase) (σ : Sign) (x : ℕ × Site) (E : ℂ) :
    ‖signedSite p σ x E‖=‖siteCoefficient (particleNumber p x.1) x.2.1.natAbs x.2.2 E‖ := by
  cases σ <;> simp [signedSite,signValue]

theorem analytic_signedSite (p : Phase) (σ : Sign) (x : ℕ × Site) :
    AnalyticOnNhd ℂ (signedSite p σ x) slitEnergySet := by
  intro E hE
  have h := physical_site_analytic (particleNumber p x.1) x.2.1.natAbs x.2.2.natAbs E hE
  have he : siteCoefficient (particleNumber p x.1) x.2.1.natAbs x.2.2 =
      siteCoefficient (particleNumber p x.1) x.2.1.natAbs (x.2.2.natAbs:ℤ) := by
    funext e
    exact site_abs_second _ _ _ _
  unfold signedSite
  simp_rw [he]
  exact analyticAt_const.mul h

theorem selected_site_sum (p : Phase) (σ : Sign) (keep : ℕ → Prop) [DecidablePred keep] {E : ℂ} (hE : E∈slitEnergySet) :
    (∑' k, if keep k then particleCoefficient σ (particleNumber p k) E else 0)=
      ∑' x : ℕ × Site, if keep x.1 then signedSite p σ x E else 0 := by
  have hraw := physical_order_site_absolute (particleNumber p) (physical_phase_order_positive p) (physical_phase_order_injective p) hE
  have hs : Summable (fun x : ℕ × Site => if keep x.1 then signedSite p σ x E else 0) := by
    apply hraw.of_norm_bounded
    intro x
    split_ifs <;> simp [norm_signedSite]
  apply (hs.hasSum.prod_fiberwise _).tsum_eq
  intro k
  by_cases hk : keep k
  · simpa [hk,signedSite] using actual_particle_site_sum (particleNumber p k) (physical_phase_order_positive p k) σ hE
  · simp [hk]

theorem selected_energy_analytic (p : Phase) (σ : Sign) (keep : ℕ → Prop) [DecidablePred keep] :
    AnalyticOnNhd ℂ (fun e => ∑' k,if keep k then particleCoefficient σ (particleNumber p k) e else 0) slitEnergySet := by
  intro E hE
  obtain ⟨r,hr,hrU⟩ := Metric.mem_nhds_iff.mp (slitEnergySet_open.mem_nhds hE)
  let K := closedBall E (r/2)
  let U := ball E (r/2)
  have hpos := half_pos hr
  have hEU : E∈U := mem_ball_self hpos
  have hKU : K⊆slitEnergySet := (closedBall_subset_ball (by linarith : r/2<r)).trans hrU
  have hUK : U⊆K := ball_subset_closedBall
  obtain ⟨ρ,C,hρ,h1,hC,hbound⟩ := physical_site_max_bound (isCompact_closedBall E (r/2)) hKU
  let F := fun (x : ℕ × Site) (e : ℂ) => if keep x.1 then signedSite p σ x e else 0
  let M := fun x : ℕ × Site => (C*(particleNumber p x.1:ℝ)^(3/4:ℝ))^(particleNumber p x.1)/(Nat.factorial (particleNumber p x.1):ℝ) * ρ^(particleNumber p x.1*max x.2.1.natAbs x.2.2.natAbs)
  have hM : Summable M := physical_order_envelope_summable p hρ.le h1 hC.le
  have hF (x : ℕ × Site) : DifferentiableOn ℂ (F x) U := by
    by_cases hx : keep x.1
    · simpa only [F,ite_eq_left hx] using ((analytic_signedSite p σ x).differentiableOn.mono (hUK.trans hKU))
    · simpa only [F,ite_eq_right hx] using (differentiableOn_const (c:=0) : DifferentiableOn ℂ (fun _ : ℂ => (0:ℂ)) U)
  have hb (x : ℕ × Site) (z : ℂ) (hz : z∈U) : ‖F x z‖≤M x := by
    have h := hbound z (hUK hz) (particleNumber p x.1) x.2.1 x.2.2
    by_cases hx : keep x.1
    · simpa [F,hx,norm_signedSite,M] using h
    · simpa [F,hx] using (norm_nonneg _).trans h
  have h := (Complex.differentiableOn_tsum_of_summable_norm hM hF isOpen_ball hb).analyticOnNhd isOpen_ball E hEU
  apply h.congr
  filter_upwards [slitEnergySet_open.mem_nhds hE] with z hz
  exact (selected_site_sum p σ keep hz).symm

theorem fullEnergy_analytic (p : Phase) (σ : Sign) : AnalyticOnNhd ℂ (fullEnergy p σ) slitEnergySet := by
  intro E hE
  have h := selected_energy_analytic p σ (fun _ => True) E hE
  change AnalyticAt ℂ (fun e => ∑' k,particleCoefficient σ (particleNumber p k) e) E
  simpa only [ite_true] using h

theorem tailEnergy_analytic (p : Phase) (σ : Sign) (cutoff : ℕ) : AnalyticOnNhd ℂ (tailEnergy p σ cutoff) slitEnergySet :=
  selected_energy_analytic p σ (fun k => cutoff<particleNumber p k)

end
end LinIsing.ISO
