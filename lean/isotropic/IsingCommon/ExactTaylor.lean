import IsingCommon.ExactRemainder
import IsingCommon.UISDCEqualProofSharpTaylor

/-! Integrate the regularized jet along each ray. Uniqueness of lower
limits identifies one and the same Taylor polynomial on all rays. -/
namespace LinIsing.ISO.Sharp
noncomputable section
open Complex Filter Set MeasureTheory Metric Asymptotics
open BoundaryJets.Appendix BoundaryJets.RadialContinuation
open IsingBulk.AnisoF002.NegativeHT.Angular
open LinIsing.UISDC.Radial.Chart
open scoped BigOperators Topology Real
variable {n m : ℕ} {x q : ℝ} {σ : Sign}
set_option maxHeartbeats 1000000
variable {S U : Set ℂ} {F G α φ : ℂ → ℂ} {A : ℂ} {k j : ℕ}
set_option backward.isDefEq.respectTransparency false

open LinIsing.UISDC.RealRadialCalculus

def TaylorPart (k : ℕ) (b : ℕ → ℂ) (z : ℂ) :=
  ∑ j∈Finset.range k,b j*z^j/(j.factorial:ℂ)

def Expansion (S : Set ℂ) (F : ℂ → ℂ) (k : ℕ) (A : ℂ) : Prop :=
  ∃ b : ℕ → ℂ, (∀ j<k,Tendsto (iteratedDeriv j F) (𝓝[S] 0) (𝓝 (b j))) ∧
    ∀ τ : ℂ, τ≠0 →
      Tendsto (fun t : ℝ=>τ*(t:ℂ)) (𝓝[>] 0) (𝓝[S] 0) →
      (fun t : ℝ=>F (τ*t)-TaylorPart k b (τ*t)-A*(τ*t)^k*Complex.log (τ*t))
        =O[𝓝[>] 0] (fun t=>‖τ*(t:ℂ)‖^k)

theorem ray_jet {τ : ℂ} {t : ℝ} (ha : AnalyticAt ℂ G (τ*t)) (j : ℕ) :
    HasDerivAt (fun s : ℝ=>τ^j * iteratedDeriv j G (τ*s))
      (τ^(j+1)*iteratedDeriv (j+1) G (τ*t)) t := by
  have he := ((analytic_energy_derivative ha j).differentiableAt.hasDerivAt.comp (t:ℂ)
    ((hasDerivAt_id' (t:ℂ)).const_mul τ)).comp_ofReal
  convert! he.const_mul (τ^j) using 1
  rw [iteratedDeriv_succ,pow_succ]
  ring

theorem LogGerm.expansion (hg : LogGerm S F k A) (hs : S⊆slitPlane) :
    Expansion S F k A := by
  choose! b hb using hg.lower
  refine ⟨b,hb,?_⟩
  intro τ ht hr
  let G := regularPart F k A
  let D := fun j (t:ℝ)=>τ^j*iteratedDeriv j G (τ*t)
  obtain ⟨M,hM,hm⟩ := regular_bound hg hs
  obtain ⟨a,ha,hu⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    (hr.eventually ((regular_analytic_at hg hs).and hm))
  have hd (j : ℕ) (t : ℝ) (h : t∈Ioc 0 a) : HasDerivAt (D j) (D (j+1) t) t :=
    ray_jet (hu h).1 j
  obtain ⟨c,E,hE,hc,hbound⟩ := jet_chain_weighted_taylor k D ha
    (show 0≤‖τ^k‖*M by positivity) (show (0:ℝ)≤1 by norm_num) (W:=fun _=>1)
    (fun _ _=>zero_le_one) intervalIntegrable_const (by intro x _;simp)
    (fun j _ x h=>hd j x h) (fun j _ x h=>(hd j x h).continuousAt.continuousWithinAt)
    (by
      intro t h
      rw [mul_one]
      dsimp only [D]
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hu h).2 (norm_nonneg _))
  have he (j : ℕ) (hj : j<k) : c j=τ^j*b j :=
    tendsto_nhds_unique (hc j hj) (((regular_lower hg hs hj (hb j hj)).comp hr).const_mul (τ^j))
  have hp (t : ℝ) : boundaryJetPolynomial k c t=TaylorPart k b (τ*t) := by
    unfold boundaryJetPolynomial TaylorPart
    apply Finset.sum_congr rfl
    intro j hj
    rw [he j (Finset.mem_range.mp hj),mul_pow]
    ring
  apply IsBigO.of_bound (E / ‖τ‖^k)
  filter_upwards [Ioc_mem_nhdsGT ha] with t h
  have v := hbound t h
  rw [hp,mul_one] at v
  have e : D 0 t - TaylorPart k b (τ*t) =
      F (τ*t)-TaylorPart k b (τ*t)-A*(τ*t)^k*Complex.log (τ*t) := by
    simp only [D,G,iteratedDeriv_zero,pow_zero,one_mul,regular_formula];ring
  rw [←e,Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _),norm_mul,norm_real,
    Real.norm_eq_abs,abs_of_pos h.1,mul_pow,←mul_assoc,div_mul_cancel₀ _
      (pow_ne_zero k (norm_ne_zero_iff.mpr ht))]
  exact v

end
end LinIsing.ISO.Sharp

