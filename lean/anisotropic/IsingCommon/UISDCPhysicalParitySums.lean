import IsingCommon.UISDCLocalNamedSusceptibility
import IsingCommon.UISDCNoncollinearBudget

/-! Reinsert the physical square root and the finite-volume normalization
for each true odd and even angular coefficient on the two-coupling collar. -/
namespace LinIsing.UISDC.PhysicalBoundary
noncomputable section
open Complex Set Filter Negative Negative.Transport Noncollinear
open scoped Topology BigOperators

def oddPhase : Phase→Bool | .high=>true | .low=>false

def physicalIndexStart : Phase→ℕ | .high=>1 | .low=>2

def angularFactor (phase : Phase) (sheet : ℤ) (K : Coupling) :=
  match phase with | .high=>highAngularFactor sheet K | .low=>globalPrefix .low K

theorem retained_parity_sum (phase : Phase) (f : ℕ→ℂ) :
    (∑' N : ℕ,if Collar.keep (Collar.physicalParity (physicalIndexStart phase)) (physicalIndexStart phase) N then f N else 0)=
      ∑' k : ℕ,f (particleIndex phase k) := by
  let α:=physicalIndexStart phase
  let u:=fun N : ℕ=>if Collar.keep (Collar.physicalParity α) α N then f N else 0
  have hi : Function.Injective (particleIndex phase) := by
    intro i j h
    cases phase <;> simp only [particleIndex] at h <;> omega
  have hs : Function.support u⊆range (particleIndex phase) := by
    intro N hN
    have hk : Collar.keep (Collar.physicalParity α) α N=true := by
      by_contra h
      exact hN (by simp [u,h])
    cases phase with
    | high =>
      simp only [α,physicalIndexStart,Collar.keep,Collar.physicalParity,Bool.and_eq_true,decide_eq_true_eq] at hk
      have hodd := hk.2.mpr True.intro
      exact ⟨N/2,by simp only [particleIndex];omega⟩
    | low =>
      simp only [α,physicalIndexStart,Collar.keep,Collar.physicalParity,Bool.and_eq_true,decide_eq_true_eq] at hk
      exact ⟨N/2-1,by simp only [particleIndex];omega⟩
  change (∑' N,u N)=_
  rw [←hi.tsum_eq hs]
  apply tsum_congr
  intro k
  have hk : Collar.keep (Collar.physicalParity α) α (particleIndex phase k)=true := by
    cases phase <;> simp [α,physicalIndexStart,particleIndex,Collar.keep,Collar.physicalParity]
  simp only [u,ite_eq_left hk]
  
theorem even_normalization_powers {s b u : ℂ} (hs : s≠0) (hu : u^2=b) (k : ℕ) :
    (s^2*b)^(k+1)*b^(ISO.pairCount (2*k+2))/s^(2*k+2)=u^((2*k+2)^2) := by
  let n:=2*k+2
  have hx:=ISO.twice_pairCount_add n
  rw [←pow_two] at hx
  have he : 2*(k+1+ISO.pairCount n)=n^2 := by dsimp only [n] at hx ⊢;omega
  have hs₂ : (s^2)^(k+1)=s^n := by rw [←pow_mul];congr 1
  rw [←he,pow_mul,hu,pow_add b,mul_pow,hs₂]
  change (s^n*b^(k+1))*b^ISO.pairCount n/s^n=_
  field_simp

theorem global_even_from_angular_site {K : Coupling} (hS : S K≠0) (hT : T K≠0) (k : ℕ) (sheet : ℤ) :
    K∈phaseDomain .low → globalParticle .low k K=globalPrefix .low K*
      Angular.coefficient (2*k+2) false (chosenLog sheet (Frontier.ratioB K)) (angularEnergy K) := by
  intro hK
  let n:=2*k+2
  let B:=Frontier.ratioB K
  let U:=chartRoot sheet B
  have hB : B≠0:=div_ne_zero hT hS
  have hsite:=RealLattice.complex_angular_site .low hK hS n (by dsimp [n];omega)
  have hv : fullSiteSum K n=B^ISO.pairCount n*Angular.coefficient n false 0 (angularEnergy K)/S K^n :=
    (eq_div_iff (pow_ne_zero _ hS)).mpr (by simpa only [B,Frontier.ratioB,mul_comm (fullSiteSum K n)] using hsite)
  have hp : p K=S K^2*B:=by unfold p B Frontier.ratioB;field_simp
  change globalPrefix .low K*p K^(k+1)*fullSiteSum K n=globalPrefix .low K*Angular.coefficient n false (chosenLog sheet B) (angularEnergy K)
  have weight : p K^(k+1)*B^ISO.pairCount n/S K^n=U^(n^2) := by
    rw [hp]
    exact even_normalization_powers hS (chartRoot_sq sheet hB) k
  rw [hv,logarithm_in_angular_coefficient]
  calc
    _=globalPrefix .low K*(p K^(k+1)*B^ISO.pairCount n/S K^n)*Angular.coefficient n false 0 (angularEnergy K) := by ring
    _=_ := by rw [weight];ring

theorem actual_endpoint_energy {d : ℕ} (F : Collar.Family d) (η : Fin d→ℂ) (K : Coupling)
    {h : ℂ} (he : h=Frontier.ratioC K-(Angular.kernelSign F.negativeEndpoint)*Frontier.ratioB K)
    (hB : F.chart h η=Frontier.ratioB K) (n : ℕ) :
    Collar.coeff F n h η=Angular.coefficient n false (chosenLog F.logSheet (Frontier.ratioB K)) (angularEnergy K) := by
  unfold Collar.coeff Angular.noncollinearCoefficient
  rw [hB]
  congr 1
  funext q
  rw [he]
  unfold Frontier.ratioB Frontier.ratioC angularEnergy angularNumerator
  ring

theorem actual_coupling_full_sum {d : ℕ} (F : Collar.Family d) (η : Fin d→ℂ) (phase : Phase)
    {K : Coupling} (hK : K∈phaseDomain phase) (hS : S K≠0) (hT : T K≠0) {h : ℂ}
    (he : h=Frontier.ratioC K-(Angular.kernelSign F.negativeEndpoint)*Frontier.ratioB K)
    (hB : F.chart h η=Frontier.ratioB K) :
    susceptibility phase K=angularFactor phase F.logSheet K*Collar.mixedTail F (physicalIndexStart phase) h η := by
  unfold Collar.mixedTail Collar.tail
  rw [retained_parity_sum,←tsum_mul_left]
  apply tsum_congr
  intro k
  change globalParticle phase k K=angularFactor phase F.logSheet K*Collar.coeff F (particleIndex phase k) h η
  rw [actual_endpoint_energy F η K he hB]
  cases phase with
  | high => exact global_odd_from_angular_site hS hT k F.logSheet (RealLattice.complex_angular_site .high hK hS _ (by omega))
  | low => exact global_even_from_angular_site hS hT k F.logSheet hK

end
end LinIsing.UISDC.PhysicalBoundary
