import IsingCommon.RealTransferPositive

/-! The twist is auxiliary: on the charge −τ sector the actual periodic
row transfer has exactly the same action, including the wrap bond. -/
namespace LinIsing.UISDC.RealSpin.Spin
noncomputable section
open Matrix CAR Matching
open scoped Matrix
variable {n : ℕ} {τ : Twist}

def vertical (i : Fin n) := Z (finRotate n i) * Z i
def side (y : Boost) (n : ℕ) := sweep (List.finRange n) y.u y.v vertical
def physical (x y : Boost) (n : ℕ) := side y n * x.layer (across n) * side y n

theorem vertical_parity (i : Fin n) : allFlip * vertical i = vertical i * allFlip := by
  rw [vertical,←mul_assoc,allFlip_Z,neg_mul,mul_assoc,allFlip_Z,mul_neg,neg_neg,mul_assoc]

theorem side_parity (y : Boost) (n : ℕ) : allFlip * side y n = side y n * allFlip :=
  sweep_comm _ _ (fun i _ => vertical_parity i)

theorem physical_parity (x y : Boost) (n : ℕ) : allFlip * physical x y n = physical x y n * allFlip := by
  rw [physical,←mul_assoc,←mul_assoc,side_parity,mul_assoc (side _ _) allFlip (x.layer _),
    x.layer_parity,mul_assoc,mul_assoc (x.layer _) allFlip,side_parity]
  simp only [mul_assoc]

variable {A : Op (Row (Fin n))}

theorem vertical_agrees (h : allFlip*A = (-τ.sign) • A) (i : Fin n) :
    vertical i * A = (along n τ).op i * A := by
  by_cases hi : i.val + 1=n
  · rw [along_seam _ _ hi]
    change vertical i * A = ((-τ.sign) • (allFlip * vertical i))*A
    rw [smul_mul_assoc,vertical_parity,mul_assoc,h,mul_smul_comm,smul_smul,neg_mul_neg,τ.sq,one_smul]
  · rw [along_inside _ _ hi]
    rfl

theorem side_agrees' (h : allFlip*A = (-τ.sign) • A) (y : Boost) (l : List (Fin n)) :
    sweep l y.u y.v vertical * A = sweep l y.u y.v (along n τ).op * A := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    have k : allFlip * (sweep l y.u y.v vertical * A) =
        (-τ.sign) • (sweep l y.u y.v vertical * A) := by
      rw [←mul_assoc,sweep_comm _ _ (fun j _ => vertical_parity j),mul_assoc,h,mul_smul_comm]
    change boost y.u y.v (vertical i) * sweep l y.u y.v vertical * A =
      boost y.u y.v ((along n τ).op i) * sweep l y.u y.v (along n τ).op * A
    rw [mul_assoc,mul_assoc _ (sweep _ _ _ (along n τ).op),←ih,boost,boost,add_mul,add_mul,
      smul_mul_assoc y.v,smul_mul_assoc y.v,vertical_agrees k]

theorem physical_agrees (h : allFlip*A = (-τ.sign) • A) (x y : Boost) :
    physical x y n * A = transfer x y n τ * A := by
  have e : side y n * A = y.layer (along n τ) * A := side_agrees' h y _
  have k : allFlip * (x.layer (across n) * (side y n * A)) =
      (-τ.sign) • (x.layer (across n) * (side y n * A)) := by
    rw [←mul_assoc,x.layer_parity,mul_assoc,←mul_assoc allFlip,side_parity,mul_assoc _ allFlip,h,
      mul_smul_comm,mul_smul_comm]
  have g : side y n * (x.layer (across n) * (side y n * A)) =
      y.layer (along n τ) * (x.layer (across n) * (side y n * A)) := side_agrees' k y _
  simp only [physical,transfer,mul_assoc]
  rw [g,e]

theorem phys_eigen {x y : Boost} {z a : Fin n → ℂ} {r : Fin n → ℝ}
    (he : Even n) (f : Frame z a) (ht : ∀ i, z i^n = τ.sign)
    (h : ∀ i, Shell x.double y (z i) (a i) (r i)) (hr : ∀ i, 0 < r i)
    (s : List (Fin n)) (hp : allFlip * sector (modes z a) (ground z a) s =
      (-τ.sign) • sector (modes z a) (ground z a) s) :
    physical x.double y n * sector (modes z a) (ground z a) s =
      ((lambda r * (s.map r).prod : ℝ):ℂ) • sector (modes z a) (ground z a) s := by
  have k := (shell_action (r:=fun i => (r i:ℂ)) f ht h).eigen f.system
    (List.nodup_finRange n) (by simp) s
  rw [←ground,shell_vacuum he f ht h hr] at k
  rw [physical_agrees hp,Complex.ofReal_mul,complex_prod]
  exact k

end
end LinIsing.UISDC.RealSpin.Spin
