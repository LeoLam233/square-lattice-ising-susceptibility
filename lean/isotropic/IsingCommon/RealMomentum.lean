import IsingCommon.RealTwistGate
import IsingCommon.RealTwists

/-! Occupation momentum and flip parity from twisted translation. -/
namespace LinIsing.UISDC.RealSpin.Spin
noncomputable section
open Matrix CAR Matching
open scoped Matrix BigOperators
variable {n : ℕ} [NeZero n] {τ : Twist} {z : ℂ}

theorem twisted_wave (hz : z^n = τ.sign) (hz' : z ≠ 0) (a b : ℂ) :
    twisted n τ * wave n z a b = z⁻¹ • (wave n z a b * twisted n τ) := by
  unfold wave lin
  rw [Finset.mul_sum,Finset.sum_mul,Finset.smul_sum]
  refine Fintype.sum_equiv (finRotate n) _ _ ?_
  intro i
  have k : z^i.val * (along n τ).s i = z⁻¹ * z^(finRotate n i).val := by
    have e := along_phase τ hz i
    rw [mul_comm,mul_comm z] at e
    change z^((along n τ).e i).val * (along n τ).s i = z^i.val * z at e
    apply mul_left_cancel₀ hz'
    rw [←mul_assoc,mul_comm z,←e,mul_assoc,(along n τ).sq,mul_one,←mul_assoc,mul_inv_cancel₀ hz',
      one_mul]
    rfl
  have d (a : ℂ) : waveFun n z a i * (along n τ).s i =
      z⁻¹ * waveFun n z a (finRotate n i) := by
    rw [waveFun,waveFun,mul_assoc,k,mul_left_comm]
  simp only [atom,mul_add,add_mul,mul_smul_comm,smul_mul_assoc,twisted_p,twisted_q,
    smul_add,smul_smul,d]

theorem twisted_action {z a : Fin n → ℂ} (f : Frame z a) (ht : ∀ i,z i^n = τ.sign) :
    Action (twisted n τ) (modes z a) z := by
  have hz (i) := left_ne_zero_of_mul_eq_one (f.phase i)
  apply action_mk _ _ hz
  · intro i
    have e : star (z i)^n = τ.sign := by rw [←star_pow,ht,τ.real]
    have k : (star (z i))⁻¹ = z i := inv_eq_of_mul_eq_one_left (f.phase i)
    rw [modes,ann_adj,twisted_wave e (right_ne_zero_of_mul_eq_one (f.phase i)),k]
  · intro i
    rw [modes,ann,twisted_wave (ht i) (hz i),smul_smul,mul_inv_cancel₀ (hz i),one_smul]

omit [NeZero n] in
theorem parity_action (z a : Fin n → ℂ) (he : Even n) :
    Action allFlip (modes z a) (fun _ => -1) := by
  have rev := reversal (List.nodup_finRange n) (fun i => by simp) (by simpa using he)
  have h (i) : modes z a i ∈ oddSpace (word p (List.finRange n)) := lin_mem rev _ _
  apply action_mk _ _ (by norm_num)
  · intro i
    rw [neg_one_smul]
    exact (rev.adj_mem (h i)).1
  · intro i
    rw [neg_one_smul,(h i).1,neg_neg]

end
end LinIsing.UISDC.RealSpin.Spin
