import IsingCommon.UISDCLocalPhysicalDensity
import IsingCommon.UISDCLocalFourthPairSum

/-! Original 2393–2405. Each mode occurs exactly n−1 times in the full
triangular pair sum. Therefore both logarithmic linear terms vanish at
the pole, including at angular coincidences. -/
namespace LinIsing.UISDC.Negative
noncomputable section
open Set Filter Complex
open IsingBulk.AnisoF002.Isotropic
open scoped Topology BigOperators

theorem triangular_components {n : ℕ} (e : Fin n→ℝ) :
    ∑ p∈indexPairs n,(e p.1+e p.2)=((n:ℝ)-1)*(∑ i,e i) := by
  have h := Fourth.twice_upper_triangle (fun i j => e i+e j) (fun i j => add_comm _ _)
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,←Finset.mul_sum] at h
  rw [Finset.sum_add_distrib]
  linarith

theorem paired_linear_cancellation {n : ℕ} (e : Fin n→ℂ) (hz : (∑ i,e i)=0) :
    ∑ p∈indexPairs n,((e p.1+e p.2)/2)=0 := by
  have hsr := congrArg Complex.re hz
  have hsi := congrArg Complex.im hz
  simp only [Complex.re_sum,Complex.zero_re] at hsr
  simp only [Complex.im_sum,Complex.zero_im] at hsi
  rw [←Finset.sum_div]
  suffices (∑ p∈indexPairs n,(e p.1+e p.2))=0 by rw [this,zero_div]
  apply Complex.ext
  · simp only [Complex.re_sum,Complex.add_re,Complex.zero_re]
    exact (triangular_components (fun i => (e i).re)).trans (by rw [hsr,mul_zero])
  · simp only [Complex.im_sum,Complex.add_im,Complex.zero_im]
    exact (triangular_components (fun i => (e i).im)).trans (by rw [hsi,mul_zero])

theorem additive_log_residual {ι : Type*} (S : Finset ι) (y : ι→ℂ) (f : ℂ→ℂ) (a : ℂ) (K : ℝ)
    (hy : (∑ i∈S,y i)=0) (hb : ∀ i∈S,‖f (y i)-a*y i‖≤K*‖y i‖^2) :
    ‖∑ i∈S,f (y i)‖≤K*(∑ i∈S,‖y i‖^2) := by
  have he : (∑ i∈S,(f (y i)-a*y i))=∑ i∈S,f (y i) := by rw [Finset.sum_sub_distrib,←Finset.mul_sum,hy,mul_zero,sub_zero]
  rw [←he,Finset.mul_sum]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum hb)

theorem mean_square_pair_bound (a b : ℂ) : ‖(a+b)/2‖^2≤‖a‖^2+‖b‖^2 := by
  rw [norm_div,Complex.norm_ofNat]
  have h₁ := norm_add_le a b
  have h₂ := sq_nonneg (‖a‖-‖b‖)
  have hsum := pow_le_pow_left₀ (norm_nonneg (a+b)) h₁ 2
  nlinarith [sq_nonneg ‖a‖,sq_nonneg ‖b‖]

theorem paired_log_residual {n : ℕ} (e : Fin n→ℂ) (f : ℂ→ℂ) (a : ℂ) {K : ℝ} (hK : 0≤K)
    (hz : (∑ i,e i)=0) (hb : ∀ p∈indexPairs n,‖f ((e p.1+e p.2)/2)-a*((e p.1+e p.2)/2)‖≤K*‖(e p.1+e p.2)/2‖^2) :
    ‖∑ p∈indexPairs n,f ((e p.1+e p.2)/2)‖≤K*(n:ℝ)*(∑ i,‖e i‖^2) := by
  have h := additive_log_residual (indexPairs n) (fun p => (e p.1+e p.2)/2) f a K (paired_linear_cancellation e hz) hb
  have hsum := Finset.sum_le_sum (s:=indexPairs n) (fun p _ => mean_square_pair_bound (e p.1) (e p.2))
  rw [triangular_components (fun i => ‖e i‖^2)] at hsum
  apply h.trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hK
  exact hsum.trans (mul_le_mul_of_nonneg_right (by linarith) (Finset.sum_nonneg (fun _ _ => sq_nonneg _)))

theorem difference_square_pair_bound {n : ℕ} (v : Fin n→ℂ) :
    (∑ p∈indexPairs n,‖v p.1-v p.2‖^2)≤2*(n:ℝ)*(∑ i,‖v i‖^2) := by
  have h (a b : ℂ) : ‖a-b‖^2≤2*(‖a‖^2+‖b‖^2) := by
    have h₁ := pow_le_pow_left₀ (norm_nonneg (a-b)) (norm_sub_le a b) 2
    nlinarith only [h₁,sq_nonneg (‖a‖-‖b‖)]
  have hs := Finset.sum_le_sum (s:=indexPairs n) (fun p _ => h (v p.1) (v p.2))
  rw [←Finset.mul_sum,triangular_components (fun i => ‖v i‖^2)] at hs
  apply hs.trans
  have hN := Finset.sum_nonneg (s:=Finset.univ) (fun (i:Fin n) _ => sq_nonneg ‖v i‖)
  linarith

end
end LinIsing.UISDC.Negative
