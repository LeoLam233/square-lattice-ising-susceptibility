import IsingCommon.RealRectangle

/-! The first thermodynamic limit and the trace in the vacuum. -/
namespace LinIsing.UISDC.RealSpin.Spin
noncomputable section
open Matrix CAR Matching RealPlane Filter
open scoped Matrix Topology BigOperators
variable {Ω : Type*} [Fintype Ω]

theorem tends_trace {A : ℕ → Op Ω} {P : Op Ω} (h : Tendsto A atTop (𝓝 P)) :
    Tendsto (fun n => (A n).trace) atTop (𝓝 P.trace) :=
  tendsto_finsetSum Finset.univ (fun i _ => op_tendsto.mp h i i)

theorem len_limit (a : ℕ) : Tendsto (fun l => len l-a) atTop atTop := by
  apply tendsto_atTop.2
  intro m
  filter_upwards [eventually_ge_atTop (a+m)] with l hl
  unfold len
  omega

variable {n : ℕ} [NeZero n] {w : ℕ} {x y : ℝ}

theorem spin_zero : p (0:Fin n) = Z (0:Fin n) := by
  have h : before (0:Fin n) = (fun _ => false) := by
    funext i
    simp [before]
  rw [p,h,Xs_empty,one_mul]

theorem shift_iterate (w k : ℕ) :
    (shift (finRotate (len w)))^k * Z (0:Fin (len w)) =
      Z (idx w (k:Side w)) * (shift (finRotate (len w)))^k := by
  induction k with
  | zero =>
    rw [pow_zero,Nat.cast_zero,one_mul,mul_one]
    rfl
  | succ k ih =>
    rw [pow_succ',mul_assoc,ih,←mul_assoc,shift_Z,Nat.cast_succ,idx_add,mul_assoc]

namespace Grid
variable (g : Grid (len w) x y anti)

theorem trace_limit (hr : ∀ i,g.r i < 1) (a : ℕ) (k : Fin (len w)) :
    Tendsto (fun l => tracePair g.scaled (len l) a k) atTop
      (𝓝 ((Z 0 * g.scaled^a * Z k * g.vac).trace)) := by
  have h := g.full_limit hr
  have d : Tendsto (fun l => g.scaled^(len l)) atTop (𝓝 g.vac) :=
    h.comp (by simpa using len_limit 0)
  have e : Tendsto (fun l => g.scaled^(len l-a)) atTop (𝓝 g.vac) := h.comp (len_limit a)
  have p := tends_trace ((tendsto_const_nhds (x:=Z 0 * g.scaled^a * Z k)).mul e)
  have q := tends_trace d
  rw [g.trace_vac] at q
  have t := p.div q one_ne_zero
  rw [div_one] at t
  exact t

theorem shift_vac : shift (finRotate (len w)) * g.vac = g.vac := by
  simpa using g.momentum [] (by simp)

theorem move_spin (k : Side w) :
    Z (idx w k) * g.vac =
      (shift (finRotate (len w)))^k.val * Z 0 * g.vac := by
  have e := shift_iterate w k.val
  rw [ZMod.natCast_zmod_val] at e
  have h : shift (finRotate (len w)) * g.vac = (1:ℂ) • g.vac := by rw [g.shift_vac,one_smul]
  rw [e,mul_assoc,pow_action h,one_pow,one_smul]

def vacuumTrace (a k : ℕ) :=
  (g.scaled^a * (shift (finRotate (len w)))^k * insertSpin 0 g.vac).trace

theorem cylinder_trace (hr : ∀ i,g.r i < 1) (a : ℕ) (b : ℤ) :
    Tendsto (fun l => (periodicPair x y (a,b) w l:ℂ)) atTop
      (𝓝 (g.vacuumTrace a (b:Side w).val)) := by
  have e := g.trace_limit hr a (idx w (b:Side w))
  have k : (Z 0 * g.scaled^a * Z (idx w (b:Side w)) * g.vac).trace =
      g.vacuumTrace a (b:Side w).val := by
    rw [vacuumTrace,insertSpin,spin_zero,mul_assoc,mul_assoc,g.move_spin,Matrix.trace_mul_comm]
    simp only [mul_assoc]
  rw [k] at e
  apply e.congr'
  filter_upwards [eventually_ge_atTop a] with l hl
  exact (rectangle_trace g a b l (by unfold len; omega)).symm

theorem cylinder_eq (hr : ∀ i,g.r i < 1) (a : ℕ) (b : ℤ) :
    Tendsto (periodicPair x y (a,b) w) atTop (𝓝 (cylinderPair x y (a,b) w)) ∧
    (cylinderPair x y (a,b) w:ℂ) = g.vacuumTrace a (b:Side w).val := by
  have t := g.cylinder_trace hr a b
  have r : Tendsto (periodicPair x y (a,b) w) atTop
      (𝓝 (g.vacuumTrace a (b:Side w).val).re) := Complex.continuous_re.continuousAt.tendsto.comp t
  have k : Tendsto (periodicPair x y (a,b) w) atTop (𝓝 (cylinderPair x y (a,b) w)) := by
    rw [cylinderPair,r.limUnder_eq]
    exact r
  exact ⟨k,tendsto_nhds_unique ((Complex.continuous_ofReal.tendsto _).comp k) t⟩

end Grid
end
end LinIsing.UISDC.RealSpin.Spin
