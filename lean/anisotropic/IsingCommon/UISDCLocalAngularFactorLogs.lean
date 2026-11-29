import IsingCommon.UISDCLocalDensityScalarLogs
import IsingCommon.UISDCLocalDensityCancellation

/-! The logarithmic correction is built from the actual hyperbolic
and sine divided differences. The finite product identity remains true
at all coincident angles. -/
namespace LinIsing.UISDC.Negative
noncomputable section
open Set Filter Complex Metric
open IsingBulk.AnisoF002.Isotropic
open scoped Topology BigOperators

def angularLog {n : ℕ} (γ : ℂ) (v e : Fin n→ℂ) : ℂ :=
  -(∑ i,sinhLog γ (e i))+
  2*(∑ p∈indexPairs n,filledSineLog (v p.1-v p.2))-
  2*(∑ p∈indexPairs n,sinhLog γ ((e p.1+e p.2)/2))

def angularProduct {n : ℕ} (γ : ℂ) (v e : Fin n→ℂ) : ℂ :=
  (∏ i,(sinh (γ+e i))⁻¹)*
  ∏ p∈indexPairs n,sineHalfDiv (v p.1-v p.2)^2/(sinh (γ+(e p.1+e p.2)/2))^2

theorem angular_product_logs {n : ℕ} (γ : ℂ) (v e : Fin n→ℂ) (hc : sinh γ≠0)
    (h₁ : ∀ i,exp (sinhLog γ (e i))=sinh (γ+e i)/sinh γ)
    (h₂ : ∀ p∈indexPairs n,exp (filledSineLog (v p.1-v p.2))=2*sineHalfDiv (v p.1-v p.2))
    (h₃ : ∀ p∈indexPairs n,exp (sinhLog γ ((e p.1+e p.2)/2))=sinh (γ+(e p.1+e p.2)/2)/sinh γ) :
    angularProduct γ v e=(sinh γ)⁻¹^n*(((1/2:ℂ)^2/(sinh γ)^2)^(n.choose 2))*exp (angularLog γ v e) := by
  let L₁ := fun i => sinhLog γ (e i)
  let L₂ := fun p : Fin n × Fin n => filledSineLog (v p.1-v p.2)
  let L₃ := fun p : Fin n × Fin n => sinhLog γ ((e p.1+e p.2)/2)
  have hone (i) : (sinh (γ+e i))⁻¹=(sinh γ)⁻¹*exp (-(L₁ i)) := by
    have he : exp (L₁ i)*sinh γ=sinh (γ+e i) := (eq_div_iff hc).mp (h₁ i)
    rw [←he,Complex.exp_neg,mul_inv_rev]
  have hp (p) (hp : p∈indexPairs n) : sineHalfDiv (v p.1-v p.2)^2/(sinh (γ+(e p.1+e p.2)/2))^2=
      ((1/2:ℂ)^2/(sinh γ)^2)*exp (2*(L₂ p-L₃ p)) := by
    have hD : exp (L₃ p)*sinh γ=sinh (γ+(e p.1+e p.2)/2) := (eq_div_iff hc).mp (h₃ p hp)
    have hS : sineHalfDiv (v p.1-v p.2)=(1/2:ℂ)*exp (L₂ p) := by rw [show exp (L₂ p)=_ from h₂ p hp];ring
    rw [hS,←hD,two_mul,Complex.exp_add,Complex.exp_sub]
    field_simp
  have he : angularLog γ v e=(∑ i,-L₁ i)+∑ p∈indexPairs n,2*(L₂ p-L₃ p) := by
    simp only [angularLog,L₁,L₂,L₃,Finset.sum_neg_distrib,←Finset.mul_sum,Finset.sum_sub_distrib]
    ring
  unfold angularProduct
  rw [Finset.prod_congr rfl (fun i _ => hone i),Finset.prod_congr rfl hp,Finset.prod_mul_distrib,Finset.prod_mul_distrib,
    Finset.prod_const,Finset.card_univ,Fintype.card_fin,Finset.prod_const,card_indexPairs,←Complex.exp_sum,←Complex.exp_sum,
    he,Complex.exp_add]
  ring

theorem angular_log_estimate {n : ℕ} (γ : ℂ) (v e : Fin n→ℂ) {K : ℝ} (hK : 0≤K)
    (hz : (∑ i,e i)=0)
    (h₁ : ∀ i,‖sinhLog γ (e i)-deriv (sinhLog γ) 0*e i‖≤K*‖e i‖^2)
    (h₂ : ∀ p∈indexPairs n,‖filledSineLog (v p.1-v p.2)‖≤K*‖v p.1-v p.2‖^2)
    (h₃ : ∀ p∈indexPairs n,‖sinhLog γ ((e p.1+e p.2)/2)-deriv (sinhLog γ) 0*((e p.1+e p.2)/2)‖≤K*‖(e p.1+e p.2)/2‖^2) :
    ‖angularLog γ v e‖≤K*(∑ i,‖e i‖^2)+4*K*(n:ℝ)*(∑ i,‖v i‖^2)+2*K*(n:ℝ)*(∑ i,‖e i‖^2) := by
  let a := ∑ i,sinhLog γ (e i)
  let b := ∑ p∈indexPairs n,filledSineLog (v p.1-v p.2)
  let c := ∑ p∈indexPairs n,sinhLog γ ((e p.1+e p.2)/2)
  have ha := additive_log_residual Finset.univ e (sinhLog γ) (deriv (sinhLog γ) 0) K hz (fun i _ => h₁ i)
  have hc := paired_log_residual e _ _ hK hz h₃
  have hb : ‖b‖≤K*(2*(n:ℝ)*(∑ i,‖v i‖^2)) := by
    have hs := (norm_sum_le (indexPairs n) (fun p => filledSineLog (v p.1-v p.2))).trans (Finset.sum_le_sum h₂)
    rw [←Finset.mul_sum] at hs
    exact hs.trans (mul_le_mul_of_nonneg_left (difference_square_pair_bound v) hK)
  have H := (norm_sub_le (-a+2*b) (2*c)).trans (add_le_add (norm_add_le (-a) (2*b)) (le_refl ‖2*c‖))
  simp only [norm_neg,norm_mul,Complex.norm_ofNat] at H
  change ‖-a+2*b-2*c‖≤_
  change ‖a‖≤_ at ha
  change ‖c‖≤_ at hc
  linarith only [H,ha,hb,hc]

end
end LinIsing.UISDC.Negative
