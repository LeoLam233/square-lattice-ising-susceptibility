import IsingCommon.RealEvenDominance

/-! The full long-cylinder convergence follows from convergence of powers
on the even charge sector. -/
namespace LinIsing.UISDC.RealSpin.Spin
noncomputable section
open Matrix CAR Filter
open scoped Matrix Topology
variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
variable {F T P : Op Ω} {s : ℂ}

theorem plate_idem (hf : F*F=1) (hs : s*s=1) : plate F s * plate F s = plate F s :=
  plate_same ((plate_comm (F:=F) (Y:=F) rfl s).symm.trans (plate_F hf hs)) hs

theorem plate_pow (hf : F*F=1) (hs : s*s=1) (ht : F*T=T*F) (n : ℕ) (hn : 0 < n) :
    (plate F s * T)^n = T^n * plate F s := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases e : n=0
    · subst n
      rw [Nat.zero_add,pow_one,pow_one,plate_comm ht]
    rw [pow_succ,pow_succ,ih (Nat.pos_of_ne_zero e),←mul_assoc,
      mul_assoc (T^n) (plate F s),plate_idem hf hs,mul_assoc,plate_comm ht,mul_assoc]

omit [Fintype Ω] in
theorem plate_split (F : Op Ω) : plate F 1 + plate F (-1) = 1 := by
  rw [plate,plate,one_smul,neg_one_smul,←smul_add,add_add_add_comm,add_neg_cancel,add_zero,
    ←two_smul ℂ,smul_smul,one_div,inv_mul_cancel₀ (by norm_num : (2:ℂ) ≠ 0),one_smul]

theorem positive_limit [Nonempty Ω] {f : Ω → Ω} (hf : perm f * perm f = 1)
    (hc : perm f * T = T * perm f)
    (ht : ∀ i j, ∃ a : ℝ, 0 < a ∧ T i j = a)
    (he : Tendsto (fun n : ℕ => T^n * plate (perm f) 1) atTop (𝓝 P)) :
    Tendsto (fun n : ℕ => T^n) atTop (𝓝 P) := by
  obtain ⟨c,hc₀,hc₁,h⟩ := strict_ratio (f:=f) ht
  have h' : Tendsto (fun n : ℕ => (plate (perm f) 1 * T)^n) atTop (𝓝 P) :=
    he.congr' ((eventually_gt_atTop 0).mono fun n hn =>
      (plate_pow hf (by simp) hc n hn).symm)
  have u := h.vanish hc₀ hc₁ h'
  have k := he.add u
  rw [add_zero] at k
  apply k.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [plate_pow hf (by simp) hc n hn,←mul_add,plate_split,mul_one]

theorem pow_action {c : ℂ} (h : T * P = c • P) (n : ℕ) :
    T^n * P = (c^n) • P := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,mul_assoc,h,mul_smul_comm,ih,smul_smul,pow_succ']

theorem pow_subdominant {c : ℝ} (h : T * P = (c:ℂ) • P) (hc : 0 ≤ c) (hc' : c < 1) :
    Tendsto (fun n : ℕ => T^n * P) atTop (𝓝 0) := by
  have e := (Complex.continuous_ofReal.tendsto _).comp
    (tendsto_pow_atTop_nhds_zero_of_lt_one hc hc')
  have k : Tendsto (fun n : ℕ => (c:ℂ)^n) atTop (𝓝 0) := by
    simpa only [Function.comp_def,Complex.ofReal_pow,Complex.ofReal_zero] using e
  simpa only [pow_action h,zero_smul] using k.smul (tendsto_const_nhds (x:=P))

end
end LinIsing.UISDC.RealSpin.Spin
