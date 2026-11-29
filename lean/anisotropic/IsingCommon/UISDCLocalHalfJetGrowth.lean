import IsingCommon.UISDCLocalJetMajorants

/-! Maximize the positive Gaussian remainder at each jet index, retaining
the coefficient one half in front of j log(j+2). -/
namespace LinIsing.UISDC.Negative
noncomputable section
open Set Filter
open scoped Topology BigOperators

theorem half_gaussian_maximum {κ N J : ℝ} (hk : 0<κ) (hN : 0<N) (hJ : 0≤J) :
    J*Real.log N-κ*N^2/2≤J/2*Real.log (J+2)-J/2*Real.log κ := by
  have hJ' : 0<J+2 := by linarith
  let v := κ*N^2/(J+2)
  have hv : 0<v := by dsimp only [v];positivity
  have h := Real.log_le_sub_one_of_pos hv
  have he : Real.log v=Real.log κ+2*Real.log N-Real.log (J+2) := by
    dsimp only [v]
    rw [Real.log_div (mul_ne_zero hk.ne' (pow_ne_zero 2 hN.ne')) hJ'.ne',Real.log_mul hk.ne' (pow_ne_zero 2 hN.ne'),Real.log_pow]
    norm_num
  have hvJ : J*v≤κ*N^2 := by
    have H := mul_le_mul_of_nonneg_right (by linarith : J≤J+2) hv.le
    have he : (J+2)*v=κ*N^2 := by dsimp only [v];field_simp
    exact H.trans_eq he
  rw [he] at h
  nlinarith only [mul_le_mul_of_nonneg_left h hJ,hvJ,hJ]

theorem summable_gaussian_half_growth {A B κ C : ℝ} (hA : 0<A) (hB : 0<B) (hk : 0<κ) (hC : 0<C) :
    ∃ D>0,∀ j : ℕ,let J : ℝ := j
      let u := fun n : ℕ => (B*(n:ℝ))^j*(C*(A^n*Real.exp (-κ*(n:ℝ)^2)))
      Summable u ∧ (∑' n : ℕ,u n)≤Real.exp (J/2*Real.log (J+2)+D*J+D) := by
  let v := fun n : ℕ=>A^n*Real.exp (-(κ/2)*(n:ℝ)^2)
  have hv : Summable v := by simpa only [pow_zero,one_mul,v] using summable_polynomial_gaussian hA (half_pos hk) 0
  let L := C*∑' n,v n
  have hvpos (n) : 0<v n := by dsimp only [v];positivity
  have hL : 0<L := mul_pos hC (hv.tsum_pos (fun n=>(hvpos n).le) 0 (hvpos 0))
  let D := |Real.log B|+|Real.log κ|+|Real.log L|+1
  have hD : 0<D := by dsimp only [D];positivity
  refine ⟨D,hD,?_⟩
  intro j
  let J : ℝ := j
  let P := Real.exp (J*Real.log B+J/2*Real.log (J+2)-J/2*Real.log κ)
  let u := fun n : ℕ => (B*(n:ℝ))^j*(C*(A^n*Real.exp (-κ*(n:ℝ)^2)))
  have hJ : 0≤J := Nat.cast_nonneg _
  have hp : 0<P := Real.exp_pos _
  have hN (n : ℕ) (hn : n≠0) : (B*(n:ℝ))^j*Real.exp (-(κ/2)*(n:ℝ)^2)≤P := by
    have hn' : 0<(n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hBN : 0<B*(n:ℝ) := mul_pos hB hn'
    have he : (B*(n:ℝ))^j=Real.exp (J*(Real.log B+Real.log n)) := by
      rw [←Real.log_mul hB.ne' hn'.ne',←Real.log_pow,Real.exp_log (pow_pos hBN j)]
    rw [he,←Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith only [half_gaussian_maximum hk hn' hJ])
  have hb (n : ℕ) : u n≤(P*C)*v n := by
    by_cases hn : n=0
    · subst n
      cases j with
      | zero => simp [u,P,J,v]
      | succ j => simp only [u,Nat.cast_zero,mul_zero,zero_pow (Nat.succ_ne_zero _),zero_mul];positivity
    · have H := mul_le_mul_of_nonneg_right (hN n hn) (show 0≤C*v n by positivity)
      have he : Real.exp ( -κ*(n:ℝ)^2)=Real.exp (-(κ/2)*(n:ℝ)^2)*Real.exp (-(κ/2)*(n:ℝ)^2) := by
        rw [←Real.exp_add];congr 1;ring
      dsimp only [u,v] at H ⊢
      rw [he];linarith only [H]
  have hu₀ (n : ℕ) : 0≤u n := by dsimp only [u];positivity
  have hs := (hv.mul_left (P*C)).of_nonneg_of_le hu₀ hb
  refine ⟨hs,?_⟩
  have hg := hs.tsum_le_tsum hb (hv.mul_left (P*C))
  rw [tsum_mul_left,mul_assoc] at hg
  change (∑' n,u n)≤_
  apply hg.trans
  change P*L≤Real.exp _
  conv_lhs => rw [←Real.exp_log hL]
  dsimp only [P]
  rw [←Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hB' : Real.log B≤|Real.log B| := le_abs_self _
  have hk' : -Real.log κ≤|Real.log κ| := neg_le_abs _
  have hL' : Real.log L≤|Real.log L| := le_abs_self _
  dsimp only [D]
  nlinarith only [mul_le_mul_of_nonneg_left hB' hJ,mul_le_mul_of_nonneg_left hk' hJ,hL',
    mul_nonneg (abs_nonneg (Real.log κ)) hJ,mul_nonneg (abs_nonneg (Real.log L)) hJ,
    abs_nonneg (Real.log B),abs_nonneg (Real.log κ),hJ]

end
end LinIsing.UISDC.Negative
