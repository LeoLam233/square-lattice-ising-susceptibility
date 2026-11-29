import IsingCommon.UISDCNoncollinearArray

/-! The literal numerator of (5.1) and its holomorphically filled
quotient by any fixed block of sine squares. The identity includes all
repeated or reflected angular points. -/
noncomputable section
namespace LinIsing.UISDC.Noncollinear
open Complex PhysicalResidues Cluster Negative IsingBulk.AnisoF002.Isotropic
open scoped BigOperators

def gamma (neg : Bool) (h B q : ℂ) : ℂ := arcoshLift (W neg h B q)

def numerator {n : ℕ} (neg : Bool) (h B logB : ℂ) (q : Fin n→ℂ) : ℂ :=
  exp ((n:ℂ)^2*logB/2) * (∏ i,(sinh (gamma neg h B (q i)))⁻¹) *
    ManuscriptCauchy.unordered (fun i j=>(sin ((q i-q j)/2)/sinh ((gamma neg h B (q i)+gamma neg h B (q j))/2))^2)

def retainedZeros (l k : ℕ) (q : Fin (l+k)→ℂ) : ℂ :=
  ManuscriptCauchy.unordered (fun i j : Fin l=>sin ((q (i.castAdd k)-q (j.castAdd k))/2)^2)

def filledNumerator (l k : ℕ) (neg : Bool) (h B logB : ℂ) (q : Fin (l+k)→ℂ) : ℂ :=
  exp (((l+k:ℕ):ℂ)*logB/2) * (∏ i,ISO.oneBody (rho neg h B (q i))) *
    fixedDividedBlock l k (fun i j=>pair neg h B (q i) (q j))
      (fun i j=>dividedPair neg h B (q (i.castAdd k)) (q (j.castAdd k)))

theorem unordered_mul_scalar {n : ℕ} (a : ℂ) (P : Fin n→Fin n→ℂ) :
    ManuscriptCauchy.unordered (fun i j=>a*P i j)=a^(n.choose 2)*ManuscriptCauchy.unordered P := by
  rw [←InteriorSite.pair_order,←InteriorSite.pair_order,original_pair_order,original_pair_order]
  simp only [Finset.prod_mul_distrib,Finset.prod_const,card_indexPairs]

theorem numerator_factorization (l k : ℕ) (neg : Bool) (h B logB : ℂ) (hl : exp logB=B)
    (q : Fin (l+k)→ℂ) (hg : ∀ i j,1-rho neg h B (q i)*rho neg h B (q j)≠0) :
    numerator neg h B logB q=retainedZeros l k q*filledNumerator l k neg h B logB q := by
  let u (i : Fin (l+k)) := rho neg h B (q i)
  let g (i : Fin (l+k)) := gamma neg h B (q i)
  let P (i j : Fin (l+k)) := pair neg h B (q i) (q j)
  let S (i j : Fin (l+k)) := (sin ((q i-q j)/2)/sinh ((g i+g j)/2))^2
  let Q (i j : Fin l) := dividedPair neg h B (q (i.castAdd k)) (q (j.castAdd k))
  have hr (i) : exp (-(g i))=u i := exp_neg_arcoshLift _
  have ho (i) : (sinh (g i))⁻¹=ISO.oneBody (u i) := by
    rw [←hr];exact ISO.oneBody_exp_neg _ (by rw [hr,pow_two];exact hg i i)
  have hp (i j) : P i j=B*S i j := by
    have hs := ISO.raw_pair_squared (q i) (q j) (g i) (g j) (by rw [hr,hr];exact hg i j)
    rw [hr,hr] at hs
    exact congrArg (B*·) hs.symm
  have hup : ManuscriptCauchy.unordered P=B^((l+k).choose 2)*ManuscriptCauchy.unordered S := by
    simp_rw [show P=fun i j=>B*S i j from funext fun i=>funext fun j=>hp i j,unordered_mul_scalar]
  have huq : ManuscriptCauchy.unordered P=retainedZeros l k q*fixedDividedBlock l k P Q := by
    rw [unordered_block]
    rw [unordered_congr (fun i j (_ : i<j)=>sine_pair neg h B (q (i.castAdd k)) (q (j.castAdd k)))]
    simp only [Q,retainedZeros,fixedDividedBlock,ManuscriptCauchy.unordered,Finset.prod_mul_distrib]
    ring
  change exp (((l+k:ℕ):ℂ)^2*logB/2)*(∏ i,(sinh (g i))⁻¹)*ManuscriptCauchy.unordered S =
    retainedZeros l k q*(exp (((l+k:ℕ):ℂ)*logB/2)*(∏ i,ISO.oneBody (u i))*fixedDividedBlock l k P Q)
  simp_rw [ho]
  rw [split_particle_power,hl]
  linear_combination exp (((l+k:ℕ):ℂ)*logB/2)*(∏ i,ISO.oneBody (u i))*(huq-hup)

theorem remaining_power {A : ℝ} {B logB : ℂ} (hB : ‖B‖≤A) (hl : exp logB=B) (n : ℕ) :
    ‖exp ((n:ℂ)*logB/2)‖≤(max 1 A)^n := by
  let z := exp (logB/2)
  have hz : z^2=B := by dsimp only [z];rw [←Complex.exp_nat_mul,show ((2:ℕ):ℂ)*(logB/2)=logB by push_cast;ring,hl]
  have hn : ‖z‖^2≤A := by rwa [←norm_pow,hz]
  have hz' : ‖z‖≤max 1 A := by
    rcases le_total ‖z‖ 1 with h|h
    · exact h.trans (le_max_left _ _)
    · exact (show ‖z‖≤A by nlinarith only [h,hn,mul_nonneg (norm_nonneg z) (sub_nonneg.mpr h)]).trans (le_max_right _ _)
  rw [show (n:ℂ)*logB/2=(n:ℂ)*(logB/2) by ring,Complex.exp_nat_mul,norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg z) hz' n

end LinIsing.UISDC.Noncollinear
