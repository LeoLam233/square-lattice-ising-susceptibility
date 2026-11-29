import IsingCommon.UISDCCompactRadialControl
import IsingCommon.UISDCPhysicalCutoffPeriod

/-! Compact parameter control for the first physical singular jet.  The
bilateral transfer series has power exponent v-1 and its Laplace factor
supplies the exact scale e^(-v); the zero power is bounded separately. -/
namespace LinIsing.UISDC.Noncollinear
noncomputable section
open Set Filter Metric Complex Negative BoundaryJets.Tails
open scoped Topology BigOperators

theorem primary_transfer_exponent (m : ℕ) : transferExponent m (m+1)=alpha (m+1) := by
  unfold transferExponent alpha
  push_cast
  ring

theorem physical_rate_laplace (m k L : ℕ) {c : ℝ} (hc : 0<c) (q : ℝ) {z : ℂ} (h : 0≤z.im) :
    powerRate c m 0 (L+1) k q z ≤
      ((L+1:ℕ):ℝ)^((k:ℝ)-alpha (m+1))*Real.exp (-(c/2*z.im*((L+1:ℕ):ℝ))) := by
  unfold powerRate
  rw [Nat.add_zero,primary_transfer_exponent]
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (by positivity) _)
  apply Real.exp_le_exp.mpr
  have hN : 1≤((m+1:ℕ):ℝ) := by exact_mod_cast Nat.succ_pos m
  have hw : 0≤(Winding.windingDistance (-((m+1:ℕ):ℝ)*q))^2/((m+1:ℕ):ℝ) := by positivity
  have he : z.im≤((m+1:ℕ):ℝ)*z.im+(Winding.windingDistance (-((m+1:ℕ):ℝ)*q))^2/((m+1:ℕ):ℝ) := by
    linarith only [le_mul_of_one_le_left h hN,hw]
  have hd:=mul_le_mul_of_nonneg_left he (show 0≤c/2*((L+1:ℕ):ℝ) by positivity)
  linarith only [hd]

theorem scaled_two_sided {s : ℂ} {f : ℕ→ℂ} (hs : HasSum (fun a : ℤ=>f a.natAbs) s)
    {v c ε A H : ℝ} (hv : 0<v) (hv₁ : v≤1) (hc : 0<c) (he : 0<ε) (he₁ : ε≤1)
    (hA : 0≤A) (hH : 0≤H) (hzero : ‖f 0‖≤H)
    (hpos : ∀ L : ℕ,‖f (L+1)‖≤A*((L+1:ℕ):ℝ)^(v-1)*Real.exp (-(c*ε*((L+1:ℕ):ℝ)))) :
    ‖((ε:ℂ)*I)^(v:ℂ)*s‖≤H+2*A*((1/c)^v*Real.Gamma v) := by
  let g:=fun L : ℕ=>((L+1:ℕ):ℝ)^(v-1)*Real.exp (-(c*ε*((L+1:ℕ):ℝ)))
  have hg : Summable g := (first_power_laplace hv hv₁ (mul_pos hc he)).1
  have hdom (L : ℕ) : ‖f (L+1)‖≤A*g L := (hpos L).trans_eq (by dsimp [g];ring)
  have hn : Summable (fun L : ℕ=>‖f (L+1)‖) := (hg.mul_left A).of_nonneg_of_le (fun _=>norm_nonneg _) hdom
  have hb : ‖∑' L : ℕ,f (L+1)‖≤A*∑' L,g L :=
    (norm_tsum_le_tsum_norm hn).trans ((hn.tsum_le_tsum hdom (hg.mul_left A)).trans_eq (tsum_mul_left ..))
  have hf:=first_power_scaled hv hv₁ hc he
  have hε : 0≤ε^v:=Real.rpow_nonneg he.le _
  have hε₁ : ε^v≤1:=Real.rpow_le_one he.le he₁ hv.le
  rw [norm_mul,Complex.norm_cpow_real,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos he,norm_I,mul_one]
  rw [(bilateral_sum_fold hs).2]
  have ht:=norm_add_le (f 0) (2*∑' L : ℕ,f (L+1))
  rw [norm_mul,Complex.norm_ofNat] at ht
  calc
    _≤ε^v*(H+2*(A*∑' L,g L)) := mul_le_mul_of_nonneg_left
      (ht.trans (add_le_add hzero (mul_le_mul_of_nonneg_left hb (by norm_num)))) hε
    _=ε^v*H+2*A*(ε^v*(∑' L,g L)) := by ring
    _≤_ := add_le_add (mul_le_of_le_one_left hH hε₁) (mul_le_mul_of_nonneg_left hf (by positivity))

set_option maxHeartbeats 320000 in
set_option backward.isDefEq.respectTransparency false in
theorem physical_scaled_uniform_bound {d : ℕ} (F : Collar.Family d) (hF : Collar.Admissible F)
    {K : Set (Fin d→ℂ)} (hK : IsCompact K) (hKP : K⊆Collar.parameterSet F)
    {b : ℝ} (hb : b∈Icc F.a F.b) (m : ℕ) (hm : 0<m) :
    let k:=⌊alpha (m+1)⌋₊
    let v:=(k:ℝ)+1-alpha (m+1)
    ∃ δ>(0:ℝ),∃ M>(0:ℝ),∀ η∈K,∀ ε∈Ioo 0 δ,
      ‖((ε:ℂ)*I)^(v:ℂ)*iteratedDeriv k (fun h=>Collar.coeff F (m+1) h η) ((b:ℂ)+(ε:ℂ)*I)‖≤M := by
  let k:=⌊alpha (m+1)⌋₊
  let v:=(k:ℝ)+1-alpha (m+1)
  have ha : 0≤alpha (m+1) := by unfold alpha;push_cast;nlinarith [Nat.cast_nonneg (α:=ℝ) m]
  have hv : 0<v:=sub_pos.mpr (Nat.lt_floor_add_one _)
  have hv1 : v≤1 := by dsimp only [v];linarith only [Nat.floor_le ha]
  obtain ⟨U,hU,hbase,y,hy,c,hc,κ,hκ,ρ,hρ,H⟩:=collar_mixed_physical_powers F hF hK hKP
  obtain ⟨D,hD,_,_,H⟩:=H m hm k
  obtain ⟨V,hV,hFV,J⟩:=physical_interior_jets F hF
  obtain ⟨s,hs,hs₁,rect⟩:=common_thermal_rectangle hF hV hFV
  let A:=cauchyCost 0 ρ*powerWeight D κ (m+1)
  let H₀:=cauchyCost (mixedDirections k ([]:List (Fin d))).length ρ*powerWeight D κ (m+1)
  have hW : 0<powerWeight D κ (m+1) := by unfold powerWeight;positivity
  have hA : 0<A:=mul_pos (cauchyCost_pos 0 hρ) hW
  have hH : 0<H₀:=mul_pos (cauchyCost_pos _ hρ) hW
  refine ⟨min y s,lt_min hy hs,H₀+2*A*((1/(c/2))^v*Real.Gamma v),?_,?_⟩
  · exact add_pos hH (mul_pos (mul_pos (by norm_num) hA)
      (mul_pos (Real.rpow_pos_of_pos (one_div_pos.mpr (half_pos hc)) _) (Real.Gamma_pos_of_pos hv)))
  intro η hη ε he
  let z:=(b:ℂ)+(ε:ℂ)*I
  have hz : z.im=ε := by simp [z]
  have hr : z.re=b := by simp [z]
  have heₛ : ε<s:=he.2.trans_le (min_le_right _ _)
  have hpy : (z,η)∈Collar.strip F.a F.b y×ˢK:=⟨⟨hr ▸ hb,hz ▸ he.1.le,hz ▸ (he.2.trans_le (min_le_left _ _)).le⟩,hη⟩
  have hzσ : z∈Transfer.closedRectangle (F.a-s) (F.b+s) s :=
    ⟨⟨by rw [hr];linarith only [hb.1,hs],by rw [hr];linarith only [hb.2,hs]⟩,hz ▸ he.1.le,hz ▸ heₛ.le⟩
  have hpV: (z,η)∈V:=rect η (subset_closure (hKP hη)) z hzσ z (mem_closedBall_self hs.le)
  let f:=fun L : ℕ=>fullPowerJet F m L [] k (z,η)
  have Hj : HasSum (fun a : ℤ=>f a.natAbs) (iteratedDeriv k (fun h=>Collar.coeff F (m+1) h η) z) :=
    (J (z,η) hpV (hz ▸ he.1) (hz ▸ heₛ.trans_le hs₁) [] k).1 m
  have h₀ : ‖f 0‖≤H₀ := (H [] 0).1 (z,η) hpy
  have hL (L : ℕ) : ‖f (L+1)‖≤A*((L+1:ℕ):ℝ)^(v-1)*Real.exp (-((c/2)*ε*((L+1:ℕ):ℝ))) := by
    have hh : ‖f (L+1)‖≤A*powerRate c m 0 (L+1) k (baseAngle F.negativeEndpoint) z :=
      (H [] 0).2 (L+1) (Nat.succ_pos _) (z,η) hpy
    have rate:=physical_rate_laplace m k L (c:=c) hc (baseAngle F.negativeEndpoint) (z:=z) (hz ▸ he.1.le)
    have ex : v-1=(k:ℝ)-alpha (m+1) := by dsimp only [v];ring
    rw [hz] at rate
    rw [ex,mul_assoc]
    exact hh.trans (mul_le_mul_of_nonneg_left rate hA.le)
  exact scaled_two_sided (s:=iteratedDeriv k (fun h=>Collar.coeff F (m+1) h η) z) (f:=f)
    (v:=v) (c:=c/2) (ε:=ε) (A:=A) (H:=H₀) Hj hv hv1 (half_pos hc) he.1 (heₛ.trans_le hs₁).le hA.le hH.le h₀ hL

end
end LinIsing.UISDC.Noncollinear
