import IsingCommon.UISDCEqualProofDiagonalArcs
import IsingCommon.UISDCEqualProofFixedPrimeGaps

/-! UISDC 2098–2112. The original unequal two-grid family at one fixed
prime covers every arc of the stated angular length in the physical LT
circle, and the actual susceptibility has no two-dimensional real C^k germ
at the selected point. -/
namespace LinIsing.UISDC.Radial.FixedPrime
noncomputable section
open Set Filter Complex Metric Real ISO EqualRatio Arithmetic Chart Targets Diagonal
open IsingManuscript.UISDC
open scoped Topology ContDiff
set_option maxHeartbeats 1600000

theorem every_quadrant_point_near {p : ℕ} (hp : p.Prime) (hp₀ : 11≤p) {y : ℝ} (hy : y∈Icc 0 (Real.pi/2)) :
    ∃ j : ℕ,1≤j ∧ j<(p-1)/4 ∧ |meshAngle p j-y|≤Real.sqrt (5/2)*step p := by
  let m:=(p-1)/4
  let h:=step p
  let θ:=meshAngle p
  have hh : 0<h:=by dsimp [h,step];positivity
  have hm : 2≤m:=by dsimp [m];omega
  have hR : (3/2:ℝ)≤Real.sqrt (5/2):=by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤5/2),Real.sqrt_nonneg (5/2)]
  have hb : (3/2:ℝ)*h≤Real.sqrt (5/2)*h:=mul_le_mul_of_nonneg_right hR hh.le
  obtain ⟨hs,he⟩:=mesh_end_gaps hp hp₀
  by_cases hs₀ : y≤θ 1
  · exact ⟨1,le_rfl,by change 1<m;omega,by rw [abs_of_nonneg (sub_nonneg.mpr hs₀)];linarith [hy.1]⟩
  by_cases he₀ : θ (m-1)≤y
  · refine ⟨m-1,by omega,by change m-1<m;omega,?_⟩
    rw [abs_of_nonpos (sub_nonpos.mpr he₀)]
    change Real.pi/2-θ (m-1)≤5/4*h at he
    linarith [hy.2]
  have interval (v : ℕ) : 1≤v → v<m → θ 1≤y → y≤θ v → ∃ j : ℕ,1≤j ∧ j≤v ∧ |θ j-y|≤(3/2)*h := by
    induction v with
    | zero => omega
    | succ v ih =>
      intro hv hvm hlo hhi
      by_cases h0 : v=0
      · subst v;exact ⟨1,le_rfl,le_rfl,by rw [le_antisymm hlo hhi,sub_self,abs_zero];positivity⟩
      by_cases H : y≤θ v
      · obtain ⟨j,hj,hjv,h⟩:=ih (by omega) (by omega) hlo H
        exact ⟨j,hj,by omega,h⟩
      · have Hu:=(mesh_local_geometry hp hp₀ hv hvm).2
        have Hl:=(mesh_local_geometry hp hp₀ (by omega : 1≤v) (by omega : v<(p-1)/4)).1
        refine ⟨v,by omega,by omega,?_⟩
        rw [abs_of_nonpos (sub_nonpos.mpr (not_le.mp H).le)]
        change θ (v+1)<(((v+1:ℕ):ℝ)+1)*h at Hu
        change ((v:ℝ)+1/2)*h≤θ v at Hl
        push_cast at Hu
        linarith
  obtain ⟨j,hj,hjv,H⟩:=interval (m-1) (by omega) (by omega) (not_le.mp hs₀).le (not_le.mp he₀).le
  exact ⟨j,hj,by change j<m;omega,H.trans hb⟩

theorem translated_polar_sign (k : ℤ) (b : Bool) (φ : ℝ) :
    ∃ n : Bool,unitAngle ((k:ℝ)*Real.pi+(if b then -φ else φ))=signedScalar n b (unitAngle φ) := by
  have H : unitAngle ((k:ℝ)*Real.pi)=(-1:ℂ)^k:=by
    simp only [unitAngle,ofReal_mul,ofReal_intCast,mul_assoc,exp_int_mul,exp_pi_mul_I]
  have hu (u v : ℝ) : unitAngle (u+v)=unitAngle u*unitAngle v:=by simp [unitAngle,add_mul,Complex.exp_add]
  rw [hu,H,neg_one_zpow_eq_ite]
  by_cases he : Even k
  · refine ⟨false,?_⟩;cases b <;> simp [signedScalar,scalarReflect,he,unit_angle_conj]
  · refine ⟨true,?_⟩;cases b <;> simp [signedScalar,scalarReflect,he,unit_angle_conj]

theorem reflection_preserves_Ck_obstruction {s : ℂ} {k : ℕ} (hb : blockedRealGerm false s k) (n b : Bool) :
    blockedRealGerm false (signedScalar n b s) k := by
  rintro ⟨G,hG,he⟩
  let S:=signedScalar n b
  let C:=scalarReflect b
  let F:=C ∘ G ∘ S
  have hS : ContDiffAt ℝ k S s:=(signed_scalar_smooth n b).contDiffAt.of_le (by simp)
  have hC : ContDiffAt ℝ k C (G (S s)):=(scalar_reflect_smooth b).contDiffAt.of_le (by simp)
  have hF : ContDiffAt ℝ k F s:=hC.comp s (hG.comp s hS)
  apply hb ⟨F,hF,?_⟩
  have hm : MapsTo S (scalarDomain .low) (scalarDomain .low):=fun _ hw => signed_scalar_inside .low n b hw
  have ht : Tendsto S (𝓝[scalarDomain .low] s) (𝓝[scalarDomain .low] (S s)):=hS.continuousAt.continuousWithinAt.tendsto_nhdsWithin hm
  filter_upwards [ht.eventually he,self_mem_nhdsWithin (s:=scalarDomain .low)] with z H hz
  have hn : z≠0:=norm_pos_iff.mp (zero_lt_one.trans (show 1<‖z‖ from hz))
  change C (G (S z))=isoReduced .low z
  rw [H]
  exact (signed_scalar_observable .low n b (fun _ => rfl) hz hn).symm

theorem unequal_first_blocked {p j : ℕ} (hp : p.Prime) (hp₀ : 11≤p) (hj : 1≤j) (hjm : j<(p-1)/4) :
    blockedRealGerm false (unitAngle (meshAngle p j)) (2*p^2-1) := by
  let D:=adjacent p j
  have hD:=adjacent_admissible hp hp₀ hj hjm
  have hn : 0<particle D:=by change 0<2*p;omega
  have H:=actual_full_radial_top hD
  have hlim:=radial_scaled_limit (critical_exponent_positive hn) H.2
  have hB:=physical_radial_obstruction false (ζ:=zeta D) (norm_exp_ofReal_mul_I _)
    (critical_exponent_positive hn) (selected_amplitudes_ne_zero hD).2 hlim
  change blockedRealGerm false (unitAngle (meshAngle p j)) (radialDerivativeOrder (2*p)) at hB
  have he : radialDerivativeOrder (2*p)=2*p^2-1:=by unfold radialDerivativeOrder;rw [show (2*p)^2=4*p^2 from by ring];omega
  simpa only [he] using hB

theorem manuscript_fixed_unequal_prime_arc {p : ℕ} (hp : p.Prime) (hp₀ : 11≤p) {ell : ℝ}
    (hell : 2*Real.sqrt 10*Real.pi/p<ell) (a : ℝ) :
    ∃ j : ℕ,∃ r∈Ioo a (a+ell),∃ n b : Bool,Admissible (adjacent p j) ∧
      unitAngle r=signedScalar n b (zeta (adjacent p j)) ∧ blockedRealGerm false (unitAngle r) (2*p^2-1) := by
  let c:=a+ell/2
  let k:=⌊c/Real.pi⌋
  let t:=c-(k:ℝ)*Real.pi
  have ht : 0≤t ∧ t<Real.pi:=by
    have Hl:=(le_div_iff₀ Real.pi_pos).mp (Int.floor_le (c/Real.pi))
    have Hr:=(div_lt_iff₀ Real.pi_pos).mp (Int.lt_floor_add_one (c/Real.pi))
    dsimp [t,k];constructor <;> linarith
  let y:=if t≤Real.pi/2 then t else Real.pi-t
  have hy:y∈Icc 0 (Real.pi/2):=by dsimp [y];split_ifs with h;exact ⟨ht.1,h⟩;exact ⟨by linarith [ht.2],by linarith⟩
  obtain ⟨j,hj,hjm,H⟩:=every_quadrant_point_near hp hp₀ hy
  let φ:=meshAngle p j
  have hD:=adjacent_admissible hp hp₀ hj hjm
  have hb:=unequal_first_blocked hp hp₀ hj hjm
  have hs : Real.sqrt (5/2)*step p<ell/2:=by
    have hR : 2*Real.sqrt (5/2)=Real.sqrt 10:=by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤5/2),Real.sq_sqrt (by norm_num : (0:ℝ)≤10),Real.sqrt_nonneg (5/2),Real.sqrt_nonneg 10]
    unfold step;have he : 2*Real.sqrt 10*Real.pi/p=2*(Real.sqrt (5/2)*(2*Real.pi/p)):=by rw [←hR];ring
    linarith [he]
  have near (r : ℝ) (h : |r-c|<ell/2) : r∈Ioo a (a+ell):=by
    dsimp [c] at h;have HH:=abs_lt.mp h;constructor <;> linarith
  by_cases h:t≤Real.pi/2
  · obtain ⟨n,he⟩:=translated_polar_sign k false φ
    let r:=(k:ℝ)*Real.pi+φ
    have hnear : |r-c|<ell/2:=by
      have ht' : y=t:=ite_eq_left h
      change |φ-y|≤Real.sqrt (5/2)*step p at H
      rw [ht'] at H
      convert H.trans_lt hs using 2;dsimp [r,t];ring
    refine ⟨j,r,near r hnear,n,false,hD,he,?_⟩
    rw [show unitAngle r=signedScalar n false (unitAngle φ) from he]
    exact reflection_preserves_Ck_obstruction hb n false
  · obtain ⟨n,he⟩:=translated_polar_sign (k+1) true φ
    let r:=((k+1:ℤ):ℝ)*Real.pi-φ
    have hnear : |r-c|<ell/2:=by
      have ht' : y=Real.pi-t:=ite_eq_right h
      change |φ-y|≤Real.sqrt (5/2)*step p at H
      rw [ht'] at H
      rw [show r-c= -(φ-(Real.pi-t)) by dsimp [r,t];push_cast;ring,abs_neg]
      exact H.trans_lt hs
    refine ⟨j,r,near r hnear,n,true,hD,he,?_⟩
    rw [show unitAngle r=signedScalar n true (unitAngle φ) from he]
    exact reflection_preserves_Ck_obstruction hb n true

end
end LinIsing.UISDC.Radial.FixedPrime
