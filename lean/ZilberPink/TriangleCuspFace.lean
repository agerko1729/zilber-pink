import ZilberPink.TriangleCuspRays

/-!
# Cancellation on the leading face at the common cusp
-/

namespace ZilberPink.Legendre.TriangleCusp

open Filter CM
open scoped Topology
noncomputable section

abbrev Pol := MvPolynomial (Fin 3) ℂ

def face (P : Pol) (E : Finset Index) : Polynomial ℂ :=
  ∑ i ∈ E, Polynomial.monomial (i 2) (P.coeff i)

variable {S T : Sheet} {P : Pol}

variable {w : Index → ℕ} {b : ℂ} {F : ℂ → Coordinates.Vec 3}
    (ht : ∀ i, Tendsto (fun z => q z ^ w i * ∏ j, F z j ^ i j) cusp (𝓝 (b ^ i 2)))
include ht

private theorem limit_at_weight (i : Index) {m : ℕ} (hi : w i ≤ m) :
    Tendsto (fun z => q z ^ m * (∏ j, F z j ^ i j)) cusp
      (𝓝 (if w i = m then b^i 2 else 0)) := by
  by_cases he : w i = m
  · rw [if_pos he,← he]
    exact ht i
  rw [if_neg he]
  have hh := (q_limit.pow (m - w i)).mul (ht i)
  rw [zero_pow (by omega : m - w i ≠ 0),zero_mul] at hh
  simpa only [← mul_assoc,← pow_add,Nat.sub_add_cancel hi] using hh

theorem any_leading_face (hp : P ≠ 0) (h : ∀ᶠ z in cusp, MvPolynomial.eval (F z) P = 0) :
    ∃ E ⊆ P.support, E.Nonempty ∧
      (∀ i ∈ E, ∀ j ∈ E, w i = w j) ∧ (face P E).eval b = 0 := by
  classical
  have hn : P.support.Nonempty := Finset.nonempty_iff_ne_empty.mpr (by simpa using hp)
  obtain ⟨a,ha,hm⟩ := P.support.exists_max_image w hn
  let m := w a
  let E := P.support.filter (fun i => w i = m)
  refine ⟨E,Finset.filter_subset ..,⟨a,Finset.mem_filter.mpr ⟨ha,rfl⟩⟩,?_,?_⟩
  · exact fun _ hi _ hj => (Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm
  let G := fun z => q z ^ m * MvPolynomial.eval (F z) P
  have hf : G =ᶠ[cusp] fun _ => 0 := h.mono fun _ he => mul_eq_zero_of_right _ he
  have hh : Tendsto G cusp (𝓝 ((face P E).eval b)) := by
    have h' := tendsto_finsetSum P.support (fun i hi => (limit_at_weight ht i (hm i hi)).const_mul (P.coeff i))
    have he (z) : G z = ∑ i ∈ P.support, P.coeff i * (q z ^ m * (∏ j, F z j ^ i j)) := by
      unfold G
      rw [MvPolynomial.eval_eq',Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => mul_left_comm ..
    rw [face,Polynomial.eval_finsetSum]
    simp only [Polynomial.eval_monomial,E,Finset.sum_filter]
    simp only [mul_ite,mul_zero] at h'
    exact h'.congr' (.of_forall fun z => (he z).symm)
  exact tendsto_nhds_unique hh (tendsto_const_nhds.congr' hf.symm)

omit ht

theorem exists_leading_face (hp : P ≠ 0)
    (h : ∀ v ∈ lifts S.arg T.arg, MvPolynomial.eval v P = 0) :
    ∃ E ⊆ P.support, E.Nonempty ∧
      (∀ i ∈ E, ∀ j ∈ E, weight S T i = weight S T j) ∧ (face P E).eval (phase (shift S T)) = 0 := by
  apply any_leading_face (F:=fun z => triple S.arg T.arg (run S T z)) (term_limit S T) hp
  filter_upwards [(ray_tendsto (Nat.mul_pos S.pos T.pos) (-S.a)).eventually cusp_pos] with z hz
  exact h _ ⟨run S T z,hz,rfl⟩

def width (P : Pol) := P.support.sup (fun i => 2 * max (i 1) (i 2))

private theorem small_tail (hs : width P < S.n) (ht : width P < T.n) {i : Index} (hi : i ∈ P.support) :
    T.n*i 1 + S.n*i 2 < S.n*T.n := by
  have hu : 2 * max (i 1) (i 2) ≤ width P := Finset.le_sup (f:=fun i : Index => 2 * max (i 1) (i 2)) hi
  have h₁ := Nat.mul_lt_mul_of_pos_left (show 2 * i 1 < S.n by omega) T.pos
  have h₂ := Nat.mul_lt_mul_of_pos_left (show 2 * i 2 < T.n by omega) S.pos
  nlinarith only [h₁,h₂]

theorem equal_head (hs : width P < S.n) (ht : width P < T.n) {i j : Index}
    (hi : i ∈ P.support) (hj : j ∈ P.support) (hw : weight S T i = weight S T j) : i 0 = j 0 := by
  have he (a : Index) (ha : a ∈ P.support) : weight S T a / (S.n*T.n) = a 0 := by
    rw [weight,add_assoc,Nat.mul_add_div (Nat.mul_pos S.pos T.pos),Nat.div_eq_of_lt (small_tail hs ht ha),add_zero]
  rw [← he i hi,← he j hj,hw]

theorem unequal_tail {i j : Index} (h : i ≠ j) (hw : weight S T i = weight S T j) (hh : i 0 = j 0) : i 2 ≠ j 2 := by
  intro he
  have hm : i 1 = j 1 := by
    unfold weight at hw
    rw [he,hh] at hw
    exact mul_left_cancel₀ T.pos.ne' (add_left_cancel (add_right_cancel hw))
  apply h
  ext a
  fin_cases a
  · exact hh
  · exact hm
  exact he

theorem face_ne_zero {E : Finset Index} (he : E ⊆ P.support) (hn : E.Nonempty)
    (hh : ∀ i ∈ E, ∀ j ∈ E, i ≠ j → i 2 ≠ j 2) : face P E ≠ 0 := by
  classical
  obtain ⟨i,hi⟩ := hn
  have hc : (face P E).coeff (i 2) = P.coeff i := by
    rw [face,Polynomial.finsetSum_coeff,Finset.sum_eq_single i]
    · simp
    · intro j hj hn
      simp [Polynomial.coeff_monomial,hh j hj i hi hn]
    exact fun h => (h hi).elim
  intro h
  rw [h,Polynomial.coeff_zero] at hc
  exact (MvPolynomial.mem_support_iff.mp (he hi)) hc.symm

end
end ZilberPink.Legendre.TriangleCusp
