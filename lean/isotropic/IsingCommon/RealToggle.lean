import IsingCommon.RealSwitchVacuum

/-! Exact reindexing of a signed finite-cylinder summand by symmetric
difference with the singleton zero mode. -/
namespace LinIsing.UISDC.RealSpin.Curve
noncomputable section
open Spin External
open scoped BigOperators
variable {m n : ℕ} [NeZero m] [NeZero n] {x y : ℝ}

def waveTerm {n : ℕ} (p θ : Fin n → ℝ) (L : ℝ) (a k : ℕ) (t : List (Fin n)) : ℂ :=
  ((L * (t.map p).prod:ℝ):ℂ)^a * (t.map (fun i => phase (θ i))).prod^k

def weightTerm {n : ℕ} (W : Fin n → ℝ) (K : Fin n → Fin n → ℝ) (R : ℝ) (t : List (Fin n)) :=
  R * (t.map W).prod * Wick.pairProd K t

namespace Fan
variable (u : Fan m n)

theorem Ktail (x y : ℝ) (t : List (Fin n)) (ht : u.z ∉ t) :
    Wick.pairProd (u.Kp x y) t = Wick.pairProd (u.Kt x y) t := by
  induction t with
  | nil => rfl
  | cons i t ih =>
    have a : i ≠ u.z := by intro e;exact ht (by simp [e])
    have b : u.z ∉ t := fun h => ht (List.mem_cons_of_mem _ h)
    rw [Wick.pairProd,Wick.pairProd,ih b]
    congr 2
    exact List.map_congr_left fun j hj => u.K_rest x y a (by rintro rfl;exact b hj)

theorem Wtail (h : realPhase .high x y) (t : List (Fin n)) (ht : u.z ∉ t) :
    (t.map (u.Ws x y)).prod =
      (t.map (u.Wt x y)).prod * (t.map (u.Kt x y u.z)).prod := by
  rw [←List.prod_map_mul]
  congr 1
  exact List.map_congr_left fun i hi => u.W_switch h (by rintro rfl;exact ht hi)

theorem Kcancel (h : realPhase .high x y) (t : List (Fin n)) (ht : u.z ∉ t) :
    (t.map (u.Kp x y u.z)).prod * (t.map (u.Kt x y u.z)).prod = 1 := by
  rw [←List.prod_map_mul]
  have e : (t.map fun i => u.Kp x y u.z i * u.Kt x y u.z i) = t.map (fun _ => (1:ℝ)) :=
    List.map_congr_left fun i hi => u.K_switch h (by rintro rfl;exact ht hi)
  rw [e];simp

theorem weight_on (h : realPhase .high x y) (t : List (Fin n)) (ht : u.z ∉ t) :
    weightTerm (u.Ws x y) (u.Kp x y) (u.Rs x y) t =
    weightTerm (u.Wt x y) (u.Kt x y) (u.Rt x y) (u.z::t) := by
  rw [weightTerm,weightTerm,Wick.pairProd,List.map_cons,List.prod_cons,u.vacuum_switch h,
    u.Wtail h t ht,u.Ktail x y t ht]
  ring

theorem weight_off (h : realPhase .high x y) (t : List (Fin n)) (ht : u.z ∉ t) :
    weightTerm (u.Ws x y) (u.Kp x y) (u.Rs x y) (u.z::t) =
    weightTerm (u.Wt x y) (u.Kt x y) (u.Rt x y) t := by
  rw [weightTerm,weightTerm,Wick.pairProd,List.map_cons,List.prod_cons,u.vacuum_switch h,
    u.Wtail h t ht,u.Ktail x y t ht]
  have e := congrArg₂ (· * ·) (u.zero_product h) (u.Kcancel h t ht)
  linear_combination u.Rt x y * (t.map (u.Wt x y)).prod * Wick.pairProd (u.Kt x y) t * e

theorem wave_on (h : realPhase .high x y) (a k : ℕ) (t : List (Fin n)) (ht : u.z ∉ t) :
    waveTerm (u.rp x y) u.θ (u.fs x y) a k t =
    waveTerm (u.rt x y) u.θ (u.ft x y) a k (u.z::t) := by
  have e : t.map (u.rt x y) = t.map (u.rp x y) :=
    List.map_congr_left fun _ hi => u.rt_rp x y (by rintro rfl;exact ht hi)
  have f : u.ft x y * u.rt x y u.z = u.fs x y := by
    rw [u.scale_switch h,u.z_inv h,mul_assoc,mul_inv_cancel₀ (u.rp_pos h.1 _ _).ne',mul_one]
  rw [waveTerm,waveTerm,List.map_cons,List.map_cons,List.prod_cons,List.prod_cons,e,
    u.angle_zero,(phase_one _).mpr Real.cos_zero,one_mul,←mul_assoc,f]

theorem wave_off (h : realPhase .high x y) (a k : ℕ) (t : List (Fin n)) (ht : u.z ∉ t) :
    waveTerm (u.rp x y) u.θ (u.fs x y) a k (u.z::t) =
    waveTerm (u.rt x y) u.θ (u.ft x y) a k t := by
  have e : t.map (u.rt x y) = t.map (u.rp x y) :=
    List.map_congr_left fun _ hi => u.rt_rp x y (by rintro rfl;exact ht hi)
  rw [waveTerm,waveTerm,List.map_cons,List.map_cons,List.prod_cons,List.prod_cons,e,
    u.angle_zero,(phase_one _).mpr Real.cos_zero,one_mul,←mul_assoc,u.scale_switch h]

end Fan
end
end LinIsing.UISDC.RealSpin.Curve
