import IsingCommon.RealGridPermutation

/-! Cancellation gains a whole mesh factor. All estimates apply to the
unnormalized difference of sums, not the difference of averages. -/
namespace LinIsing.UISDC.RealSpin.Mesh
noncomputable section
open Filter Set
open scoped BigOperators Real Topology

def delta (n : ℕ) (f : ℝ → ℝ) :=
  (∑ j : Fin n,f (right j)) - (∑ j : Fin n,f (mid j))

theorem delta_sub (n : ℕ) (f g : ℝ → ℝ) :
    delta n f - delta n g = delta n (fun x => f x - g x) := by
  simp only [delta,Finset.sum_sub_distrib]
  ring

variable {n : ℕ} [NeZero n] {f d : ℝ → ℝ} {ε : ℝ}

theorem cell_mvt (hd : ∀ x, HasDerivAt f (d x) x) (j : Fin n) :
    (∃ p ∈ Ioo (left j) (mid j), f (mid j)-f (left j)=step n*d p) ∧
    (∃ p ∈ Ioo (mid j) (right j), f (right j)-f (mid j)=step n*d p) := by
  have h : Continuous f := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  have a := nodes_lt j
  obtain ⟨p,hp,e⟩ := exists_hasDerivAt_eq_slope f d a.1 h.continuousOn (fun x _ => hd x)
  obtain ⟨r,hr,k⟩ := exists_hasDerivAt_eq_slope f d a.2 h.continuousOn (fun x _ => hd x)
  rw [eq_div_iff (sub_pos.mpr a.1).ne',mid,add_sub_cancel_left] at e
  rw [eq_div_iff (sub_pos.mpr a.2).ne',right_eq,add_sub_cancel_left] at k
  exact ⟨⟨p,hp,by rw [mul_comm];exact e.symm⟩,⟨r,hr,by rw [mul_comm,right_eq];exact k.symm⟩⟩

theorem cell_points (j : Fin n) {p r : ℝ} (hp : p ∈ Ioo (left j) (mid j))
    (hr : r ∈ Ioo (mid j) (right j)) : p ∈ box ∧ r ∈ box ∧ dist r p ≤ 2*step n := by
  have b := node_bounds j
  have a := hp.2.trans hr.1
  refine ⟨⟨b.1.trans hp.1.le,(a.trans hr.2).le.trans b.2⟩,
    ⟨(b.1.trans hp.1.le).trans a.le,hr.2.le.trans b.2⟩,?_⟩
  rw [Real.dist_eq,abs_of_pos (sub_pos.mpr a),←width j]
  exact sub_le_sub hr.2.le hp.1.le

theorem bound_sum (v : Fin n → ℝ) (h : ∀ j,|v j| ≤ step n*ε) :
    |∑ j,v j| ≤ π*ε := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply (Finset.sum_le_sum (s:=Finset.univ) (fun j _ => h j)).trans
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,←mul_assoc,step_mul]

theorem forward_bound (hd : ∀ x,HasDerivAt f (d x) x)
    (h : ∀ x ∈ box,|d x| ≤ ε) : |delta n f| ≤ π*ε := by
  rw [delta,←Finset.sum_sub_distrib]
  apply bound_sum
  intro j
  obtain ⟨⟨p,hp,_⟩,⟨r,hr,k⟩⟩ := cell_mvt hd j
  rw [k,abs_mul,abs_of_pos (step_pos n)]
  exact mul_le_mul_of_nonneg_left (h r (cell_points j hp hr).2.1) (step_pos _).le

theorem centered_bound (hd : ∀ x,HasDerivAt f (d x) x) (he : f (-π)=f π)
    (h : ∀ r ∈ box,∀ p ∈ box,dist r p ≤ 2*step n → |d r-d p| ≤ ε) :
    |delta n f| ≤ π*ε/2 := by
  have id : 2*delta n f = ∑ j : Fin n, ((f (right j)-f (mid j))-(f (mid j)-f (left j))) := by
    simp only [delta,Finset.sum_sub_distrib,endpoint_sum f he]
    ring
  have t : |2*delta n f| ≤ π*ε := by
    rw [id]
    apply bound_sum
    intro j
    obtain ⟨⟨p,hp,e⟩,⟨r,hr,k⟩⟩ := cell_mvt hd j
    obtain ⟨a,b,c⟩ := cell_points j hp hr
    rw [e,k,←mul_sub,abs_mul,abs_of_pos (step_pos n)]
    exact mul_le_mul_of_nonneg_left (h r b p a c) (step_pos n).le
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at t
  linarith

theorem double_bound {L P M : ℝ → ℝ → ℝ}
    (hP : ∀ x y,HasDerivAt (fun z => L z y) (P x y) x)
    (hM : ∀ x y,HasDerivAt (P x) (M x y) y)
    (he : L (-π)=L π)
    (h : ∀ r ∈ box,∀ p ∈ box,dist r p ≤ 2*step n → ∀ y ∈ box,|M r y-M p y| ≤ ε) :
    |delta n (fun x => delta n (L x))| ≤ π*(π*ε)/2 := by
  have d (x : ℝ) :
      HasDerivAt (fun z => delta n (L z)) (delta n (P x)) x := by
    unfold delta
    exact (HasDerivAt.fun_sum (u:=Finset.univ) (fun j _ => hP x (right j))).sub
      (HasDerivAt.fun_sum (u:=Finset.univ) (fun j _ => hP x (mid j)))
  apply centered_bound d (by rw [he])
  intro r hr p hp e
  rw [delta_sub]
  exact forward_bound (fun y => (hM r y).sub (hM p y)) (h r hr p hp e)

theorem mesh_zero : Tendsto (fun n : ℕ => 2*step n) atTop (𝓝 0) := by
  simpa [step] using (tendsto_const_nhds (x:=(2:ℝ))).mul
    (tendsto_const_nhds (x:=π) |>.div_atTop tendsto_natCast_atTop_atTop)

end
end LinIsing.UISDC.RealSpin.Mesh
