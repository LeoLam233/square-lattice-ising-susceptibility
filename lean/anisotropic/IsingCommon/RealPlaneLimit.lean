import IsingCommon.RealParticleSum
import IsingCommon.RealScalarSeed

/-! The two iterated thermodynamic limits of the actual ZMod tori, and
the positive-particle series with its true order-parameter subtraction. -/
namespace LinIsing.UISDC.RealSpin.Particles
noncomputable section
open Curve Spin RealPlane External Mesh Filter MeasureTheory
open scoped BigOperators Topology
variable {q : Phase} {x y : ℝ}

def continuum (q : Phase) (x y : ℝ) (v : ℤ × ℤ) (d : ℕ) :=
  if parity q d then realPrefix q (realP x y) * publishedSiteParticle x y v d else 0

theorem term_limit (h : realPhase q x y) (a : ℕ) (b : ℤ) (d : ℕ) :
    Tendsto (fun w => term q x y a b w d) atTop (𝓝 (continuum q x y (a,b) d)) := by
  by_cases hd : parity q d
  · simp only [term,continuum,hd,ite_true,common,←physical_mean h]
    have h1 := ((tendsto_const_nhds (x:=realPrefix q (realP x y))).mul
      (corr_limit h)).mul ((transfer_limit h).pow (a+d))
    have h2 := (h1.mul (corrected_average h a b d)).div_const (d.factorial:ℝ)
    simpa only [one_pow,mul_one,mul_div_assoc] using h2
  · simp only [term,continuum,hd,ite_false]
    exact tendsto_const_nhds

theorem width_limit (h : realPhase q x y) (a : ℕ) (b : ℤ) :
    Tendsto (cylinderPair x y (a,b)) atTop (𝓝 (∑' d,continuum q x y (a,b) d)) ∧
      Summable (continuum q x y (a,b)) := by
  have hn := cap_sum q x y a
  have hb := term_budget h a b
  have ht := term_limit h a b
  constructor
  · rw [show cylinderPair x y (a,b) = fun w => ∑' d,term q x y a b w d
        from funext (cylinder_eq h a b)]
    exact tendsto_tsum_of_dominated_convergence hn ht hb
  · exact hn.of_norm_bounded fun d => le_of_tendsto (ht d).norm (hb.mono fun _ e => e d)

theorem continuum_neg (q : Phase) (x y : ℝ) (v : ℤ × ℤ) :
    continuum q x y (-v) = continuum q x y v := by
  funext d
  simp only [continuum,publishedSiteParticle,Prod.fst_neg,Prod.snd_neg,Int.natAbs_neg,
    Int.cast_neg,neg_mul,Real.cos_neg]

theorem all_sites (h : realPhase q x y) (v : ℤ × ℤ) :
    Tendsto (cylinderPair x y v) atTop (𝓝 (∑' d,continuum q x y v d)) ∧
      Summable (continuum q x y v) := by
  obtain ⟨a,b⟩ := v
  by_cases ha : 0 ≤ a
  · rw [show (a,b) = ((a.toNat:ℤ),b) by rw [Int.toNat_of_nonneg ha]]
    exact width_limit h _ _
  · have e : (a,b) = -((( -a).toNat:ℤ),-b) := by
      simp [Int.toNat_of_nonneg (show 0 ≤ -a by omega)]
    have f (v : ℤ × ℤ) : cylinderPair x y (-v) = cylinderPair x y v := by
      funext w
      rw [cylinderPair,cylinderPair,show periodicPair x y (-v) w = periodicPair x y v w
        from funext (periodic_neg x y v w)]
    rw [e,f,continuum_neg]
    exact width_limit h _ _

theorem plane_series (h : realPhase q x y) (v : ℤ × ℤ) :
    Tendsto (cylinderPair x y v) atTop (𝓝 (planePair x y v)) ∧
    HasSum (continuum q x y v) (planePair x y v) := by
  obtain ⟨hl,hs⟩ := all_sites h v
  rw [planePair,hl.limUnder_eq]
  exact ⟨hl,hs.hasSum⟩

end
end LinIsing.UISDC.RealSpin.Particles
