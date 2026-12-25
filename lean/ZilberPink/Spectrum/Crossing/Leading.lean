import ZilberPink.Spectrum.Crossing.Operators
import ZilberPink.Spectrum.Crossing.Differences
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-! # Two opposite orders of a product of fields -/

namespace ZilberPink.Spectrum.Fermion

def forward (M : ℕ) (I J : List ℕ) (s : ℤ) : Mat M := V M I * Y M J s
def backward (M : ℕ) (I J : List ℕ) (s : ℤ) : Mat M :=
  sgn (I.length*J.length) • (Y M J s * V M I)
def gap (M : ℕ) (I J : List ℕ) (s : ℤ) : Mat M := forward M I J s - backward M I J s

variable {M : ℕ} (I J : List ℕ) (s : ℤ) (α β : Cut M)

theorem forward_tail (h : (energy β.val : ℤ) + 2*s + wt J < 0) :
    forward M I J s α β = 0 := by
  unfold forward
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun γ _ => ?_
  rw [Y, mask_apply, if_neg (by omega), mul_zero]

theorem backward_tail (h : (energy α.val : ℤ) < 2*s + wt J) :
    backward M I J s α β = 0 := by
  unfold backward
  rw [Matrix.smul_apply, Matrix.mul_apply]
  refine smul_eq_zero_of_right _ (Finset.sum_eq_zero fun γ _ => ?_)
  rw [Y, mask_apply, if_neg (by omega), zero_mul]

end ZilberPink.Spectrum.Fermion

/-!
## Cancellation at a finite cutoff

The energy mask gives one-sided bounds on the two orders of
multiplication. These bounds kill the boundary terms in the
differences of the truncated binomial kernels.
-/

namespace ZilberPink.Spectrum.Fermion

def coupled (i j M : ℕ) (f b : ℤ → ℤ) (s : ℤ) :=
  sgn i * leftKernel (i+j) (M-j) f s + sgn j * rightKernel (i+j) (M-i) b s

private theorem signs (i j : ℕ) : sgn j * (-1:ℤ)^(i+j) = sgn i := by
  change sgn j * sgn (i+j) = _
  rw [show sgn (i+j) = sgn j * sgn i by simp [sgn, pow_add, mul_comm], ← mul_assoc, sgn_sq, one_mul]

theorem coupled_cancel (i j M : ℕ) (f b : ℤ → ℤ) (s : ℤ)
    (hf : ∀ r ≤ s - ((M-j:ℕ):ℤ), f r = 0) (hb : ∀ r, s + ((M-i:ℕ):ℤ) ≤ r → b r = 0) :
    diff (i+j+1) (coupled i j M f b) s = sgn i * (f s - b s) := by
  unfold coupled
  rw [diff_add, diff_const_mul, diff_const_mul, diff_leftKernel _ _ _ _ hf, diff_rightKernel _ _ _ _ hb,
    pow_succ, ← mul_assoc, ← mul_assoc, signs]
  ring

theorem coupled_delta (i j M : ℕ) (s : ℤ) (hl : s < ((M-j:ℕ):ℤ)) (hr : -((M-i:ℕ):ℤ) ≤ s) :
    diff (i+j) (coupled i j M delta delta) s = sgn i := by
  unfold coupled
  rw [diff_add, diff_const_mul, diff_const_mul, leftKernel_delta _ _ _ hl, rightKernel_delta _ _ _ hr]
  rcases lt_or_ge s 0 with hs | hs
  · rw [if_pos hs, if_neg hs.not_ge, mul_zero, zero_add, signs]
  rw [if_pos hs, if_neg hs.not_gt, mul_zero, mul_one, add_zero]

def matched (i j M : ℕ) (I J : List ℕ) (α β : Cut M) : ℤ → ℤ :=
  coupled i j M (fun r => forward M I J r α β) (fun r => backward M I J r α β)

def coeffGap (M : ℕ) (I J : List ℕ) (d : ℕ) (s : ℤ) (α β : Cut M) :=
  diff d (fun r => gap M I J r α β) s

theorem matched_reduce (i j M E : ℕ) (I J : List ℕ) (d : ℕ) (s : ℤ) (α β : Cut M)
    (ha : energy α.val ≤ E) (hb : energy β.val ≤ E)
    (hl : (E:ℤ) + wt J + |s| + d + i + j < M) :
    diff (d+(i+j+1)) (matched i j M I J α β) s = sgn i * coeffGap M I J d s α β := by
  rw [diff_add_degree, coeffGap, ← diff_const_mul]
  apply diff_local
  intro u hu hv
  have hx := le_abs_self s
  have hy := neg_le_of_abs_le (le_refl |s|)
  apply coupled_cancel
  · intro r hr
    exact forward_tail I J r α β (by omega)
  · intro r hr
    exact backward_tail I J r α β (by omega)

private theorem empty_entry (M : ℕ) (s : ℤ) (α β : Cut M) :
    Y M [] s α β = if α=β then delta s else 0 := by
  by_cases h : α=β
  · subst β
    simp [Y, V, wt, delta, eq_comm]
  simp [Y, V, h]

theorem matched_empty (i j M : ℕ) (s : ℤ) (α β : Cut M) (hl : |s| + i + j < M) :
    diff (i+j) (matched i j M [] [] α β) s = sgn i * (1 : Mat M) α β := by
  have hx := le_abs_self s
  have hy := neg_le_of_abs_le (le_refl |s|)
  unfold matched
  simp only [forward, backward, List.length_nil, zero_mul, sgn_zero, one_smul, V, one_mul, mul_one, empty_entry]
  by_cases h : α=β
  · subst β
    simp only [ite_true, Matrix.one_apply_eq, mul_one]
    exact coupled_delta _ _ _ _ (by omega) (by omega)
  simp only [if_neg h, Matrix.one_apply_ne h, mul_zero]
  apply diff_eq_zero
  intro r _ _
  simp [coupled, leftKernel, rightKernel]

end ZilberPink.Spectrum.Fermion

/-!
## Contractions in the two orderings of a product

Moving an erasure to the right gives a left binomial kernel.
Moving a creation to the left gives the right kernel with the
two operators in the opposite order.
-/

namespace ZilberPink.Spectrum.Fermion
variable (M : ℕ)

theorem sgn_add (a b : ℕ) : sgn (a+b) = sgn a * sgn b := pow_add _ _ _

private def commY (A : Mat M) (J : List ℕ) (s : ℤ) :=
  A * Y M J s - sgn J.length • (Y M J s * A)

private theorem gap_step (i : ℕ) (I J : List ℕ) (s : ℤ) :
    gap M (i::I) J s = C M i * gap M I J s + sgn (I.length+J.length) • (gap M I J s * D M i) +
      (sgn I.length • (V M I * commY M (D M i) J s) +
       sgn (I.length*J.length) • (commY M (C M i) J s * V M I)) := by
  simp only [gap, forward, backward, V, List.length_cons, Nat.one_mul, sgn_add, commY,
    add_mul, mul_add, sub_mul, mul_sub, mul_smul_comm, smul_mul_assoc, smul_add, smul_sub, smul_smul, mul_assoc]
  rw [show sgn (I.length * J.length) * (sgn J.length * sgn I.length) =
    sgn I.length * (sgn J.length * sgn (I.length * J.length)) by ring]
  abel

private theorem commY_sum (b : ℕ → Mat M) (f : ℕ → ℤ) (J : List ℕ) (s : ℤ)
    (q v : ℕ → Fin J.length → ℤ)
    (h : ∀ r, r < M → commY M (b r) J s = ∑ j, q r j • Y M (J.eraseIdx j.val) (v r j)) :
    commY M (∑ r ∈ Finset.range M, f r • b r) J s =
      ∑ j, ∑ r ∈ Finset.range M, (f r * q r j) • Y M (J.eraseIdx j.val) (v r j) := by
  rw [commY, Finset.sum_mul, Finset.mul_sum, Finset.smul_sum, ←Finset.sum_sub_distrib, Finset.sum_comm]
  refine Finset.sum_congr rfl fun r hr => ?_
  rw [smul_mul_assoc, mul_smul_comm, smul_comm (sgn J.length), ←smul_sub,
    ← commY, h r (Finset.mem_range.mp hr), Finset.smul_sum]
  simp only [smul_smul]

private theorem kernel_left (i j : ℕ) (f : ℤ → ℤ) (s : ℤ) :
    (∑ r ∈ Finset.range M, ((r+i).choose i:ℤ) * r.choose j * f (s+((j:ℤ)-r))) =
      ((i+j).choose i:ℤ) * leftKernel (i+j) (M-j) f s := by
  rw [shift_choose, leftKernel]
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [show s+((j:ℤ)-↑(r+j)) = s-r by omega]

private theorem kernel_right (i j : ℕ) (f : ℤ → ℤ) (s : ℤ) :
    (∑ r ∈ Finset.range M, ((r+j).choose j:ℤ) * r.choose i * f (s+((r:ℤ)+j+1))) =
      ((i+j).choose i:ℤ) * rightKernel (i+j) (M-i) f s := by
  rw [shift_choose, Nat.add_comm j i, ←Nat.choose_symm_add, rightKernel]
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [show s+((↑(r+i):ℤ)+j+1) = s+r+↑(i+j)+1 by omega]

theorem gap_cons (i : ℕ) (I J : List ℕ) (s : ℤ) (α β : Cut M) :
    gap M (i::I) J s α β = (C M i * gap M I J s) α β +
      sgn (I.length+J.length) * (gap M I J s * D M i) α β +
      ∑ j : Fin J.length, (sgn I.length * sgn j.val * ((i+J[j]).choose i:ℤ)) *
        (sgn i * leftKernel (i+J[j]) (M-J[j]) (fun r => forward M I (J.eraseIdx j.val) r α β) s +
         sgn J[j] * rightKernel (i+J[j]) (M-i) (fun r => backward M I (J.eraseIdx j.val) r α β) s) := by
  have hd := commY_sum M (erase M) (fun r => sgn i * ((r+i).choose i:ℤ)) J s
    (fun r j => sgn j.val * (r.choose J[j]:ℤ)) (fun r j => s + ((J[j]:ℤ)-r))
    (fun r hr => erase_Y r hr J s)
  have hc := commY_sum M (create M) (fun r => (r.choose i:ℤ)) J s
    (fun r j => sgn j.val * (sgn J[j] * ((r+J[j]).choose J[j]:ℤ))) (fun r j => s + ((r:ℤ)+J[j]+1))
    (fun r hr => create_Y r hr J s)
  change commY M (D M i) J s = _ at hd
  change commY M (C M i) J s = _ at hc
  rw [gap_step, hd, hc]
  simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.sum_apply]
  rw [← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  let a := J[j]
  let L := J.eraseIdx j.val
  let F := fun r => forward M I L r α β
  let B := fun r => backward M I L r α β
  have he : sgn (I.length*J.length) = sgn I.length * sgn (I.length*L.length) := by
    have ht : I.length*J.length = I.length + I.length*L.length := by
      rw [←List.length_eraseIdx_add_one j.isLt, mul_add, mul_one, add_comm]
    rw [ht, sgn_add]
  calc
    _ = (sgn I.length * sgn j.val * sgn i) *
          (∑ r ∈ Finset.range M, ((r+i).choose i:ℤ) * r.choose a * F (s+((a:ℤ)-r))) +
        (sgn I.length * sgn j.val * sgn a) *
          (∑ r ∈ Finset.range M, ((r+a).choose a:ℤ) * r.choose i * B (s+((r:ℤ)+a+1))) := by
        rw [he, Finset.mul_sum, Finset.mul_sum]
        congr 1 <;> refine Finset.sum_congr rfl fun r _ => ?_
        · dsimp only [a, L, F, forward]
          ring
        · simp only [a, L, B, backward, Matrix.smul_apply, smul_eq_mul]
          ring
    _ = _ := by rw [kernel_left, kernel_right]; dsimp only [a, F, B, L]; ring

end ZilberPink.Spectrum.Fermion

/-! ## Unmatched operations cannot reach higher internal energies -/

namespace ZilberPink.Spectrum.Fermion

variable {M : ℕ}

private theorem create_high (i : ℕ) (α γ : Cut M) (h : energy α.val < energy γ.val) :
    C M i α γ = 0 := by
  rw [C, Matrix.sum_apply]
  refine Finset.sum_eq_zero fun j _ => ?_
  have hj : create M j α γ = 0 := by
    by_contra hn
    have := create_weight _ _ _ _ hn
    omega
  simp [hj]

private theorem erase_high (i : ℕ) (γ β : Cut M) (h : energy β.val < energy γ.val) :
    D M i γ β = 0 := by
  rw [D, Matrix.sum_apply]
  refine Finset.sum_eq_zero fun j _ => ?_
  have hj : erase M j γ β = 0 := by
    by_contra hn
    have := erase_weight _ _ _ _ hn
    omega
  simp [hj]

theorem diff_rec (E i : ℕ) (I J : List ℕ) (d : ℕ) (s : ℤ)
    (h : ∀ α β : Cut M, energy α.val ≤ E → energy β.val ≤ E → coeffGap M I J d s α β = 0)
    (α β : Cut M) (ha : energy α.val ≤ E) (hb : energy β.val ≤ E) :
    coeffGap M (i::I) J d s α β =
      ∑ j : Fin J.length, (sgn I.length * sgn j.val * ((i+J[j]).choose i : ℤ)) *
        diff d (matched i J[j] M I (J.eraseIdx j.val) α β) s := by
  have hl : diff d (fun r => (C M i * gap M I J r) α β) s = 0 := by
    simp_rw [Matrix.mul_apply]
    rw [diff_sum]
    refine Finset.sum_eq_zero fun γ _ => ?_
    rw [diff_const_mul]
    by_cases hh : energy γ.val ≤ E
    · exact mul_eq_zero_of_right _ (h γ β hh hb)
    rw [create_high i α γ (by omega), zero_mul]
  have hr : diff d (fun r => (gap M I J r * D M i) α β) s = 0 := by
    simp_rw [Matrix.mul_apply]
    rw [diff_sum]
    refine Finset.sum_eq_zero fun γ _ => ?_
    rw [diff_mul_const]
    by_cases hh : energy γ.val ≤ E
    · exact mul_eq_zero_of_left (h α γ ha hh) _
    rw [erase_high i γ β (by omega), mul_zero]
  unfold coeffGap
  simp_rw [gap_cons]
  rw [diff_add, diff_add, diff_const_mul, hl, hr, mul_zero, zero_add, zero_add, diff_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [diff_const_mul]
  rfl

end ZilberPink.Spectrum.Fermion

/-! ## The integral fermion pairing by expansion along the first row -/

namespace ZilberPink.Spectrum.Fermion

def pair : List ℕ → List ℕ → ℤ
  | [], J => if J = [] then 1 else 0
  | i::I, J => sgn I.length * sgn i * ∑ j : Fin J.length,
      sgn j.val * ((i+J[j]).choose i : ℤ) * pair I (J.eraseIdx j.val)

end ZilberPink.Spectrum.Fermion

/-!
## The pole order of a product of two fields

An unmatched field lowers the order by at least one when the
lengths agree. Matching a pair lowers it by the sum of their
indices plus one.
-/

namespace ZilberPink.Spectrum.Fermion

def pole (I J : List ℕ) := I.sum + J.sum + min I.length J.length

theorem len_erase (J : List ℕ) (j : Fin J.length) :
    (J.eraseIdx j.val).length + 1 = J.length :=
  (List.getElem_cons_eraseIdx_perm j.isLt).length_eq

theorem pole_erase (i : ℕ) (I J : List ℕ) (j : Fin J.length) :
    pole (i::I) J = pole I (J.eraseIdx j.val) + (i+J[j]+1) := by
  have hl := len_erase J j
  have hs := wt_erase J j
  simp only [wt] at hs
  simp only [pole, List.length_cons, List.sum_cons]
  omega

theorem wt_cons (i : ℕ) (I : List ℕ) : wt (i::I) = wt I + (2*i+1) := by
  simp only [wt, List.length_cons, List.sum_cons]
  omega

def enough (E M : ℕ) (I J : List ℕ) (d : ℕ) (s : ℤ) : Prop :=
  (E:ℤ) + wt I + wt J + |s| + d < M

variable {E M : ℕ} {s : ℤ}

theorem enough.tail {i : ℕ} {I J : List ℕ} {d : ℕ}
    (h : enough E M (i::I) J d s) : enough E M I J d s := by
  unfold enough at *
  rw [wt_cons] at h
  omega

theorem enough.matched {i : ℕ} {I J : List ℕ} {d : ℕ}
    (h : enough E M (i::I) J d s) (j : Fin J.length) (k : ℕ) (hk : k ≤ d) :
    enough E M I (J.eraseIdx j.val) k s ∧
      (E:ℤ) + wt (J.eraseIdx j.val) + |s| + k + i + J[j] < M := by
  unfold enough at *
  rw [wt_cons, wt_erase J j] at h
  omega

theorem coeff_vanish (I J : List ℕ) (d : ℕ) (hd : pole I J ≤ d)
    (h : enough E M I J d s) (α β : Cut M) (ha : energy α.val ≤ E) (hb : energy β.val ≤ E) :
    coeffGap M I J d s α β = 0 := by
  induction I generalizing J d α β with
  | nil =>
    apply diff_eq_zero
    intro r _ _
    simp [gap, forward, backward, V]
  | cons i I ih =>
    have hd' : pole I J ≤ d := by
      simp only [pole, List.length_cons, List.sum_cons] at hd ⊢
      omega
    rw [diff_rec E i I J d s (ih J d hd' h.tail) α β ha hb]
    refine Finset.sum_eq_zero fun j _ => ?_
    let k := d - (i+J[j]+1)
    have he := pole_erase i I J j
    have hk : d = k + (i+J[j]+1) := by omega
    obtain ⟨hn, hm⟩ := h.matched j k (by omega)
    rw [hk, matched_reduce _ _ _ _ _ _ k s α β ha hb hm,
      ih _ _ (by omega) hn α β ha hb, mul_zero, mul_zero]

end ZilberPink.Spectrum.Fermion

/-!
## The leading coefficient is an integral pairing

After taking the differences all unmatched terms vanish. Each
matched pair reduces the calculation to shorter lists. The last
match has one difference fewer than the order of cancellation.
-/

namespace ZilberPink.Spectrum.Fermion

variable {E M : ℕ} {s : ℤ}

theorem coeff_pair (I J : List ℕ) (d : ℕ)
    (hn : 0 < I.length) (he : I.length = J.length) (hd : d+1 = pole I J)
    (h : enough E M I J d s) (α β : Cut M) (ha : energy α.val ≤ E) (hb : energy β.val ≤ E) :
    coeffGap M I J d s α β = pair I J * (1 : Mat M) α β := by
  induction I generalizing J d with
  | nil => simp at hn
  | cons i I ih =>
    have hd' : pole I J ≤ d := by
      simp only [pole, List.length_cons, List.sum_cons] at hd he ⊢
      omega
    rw [diff_rec E i I J d s (coeff_vanish I J d hd' h.tail) α β ha hb,
      pair, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hp := pole_erase i I J j
    have hl : I.length = (J.eraseIdx j.val).length := by
      have := len_erase J j
      rw [List.length_cons] at he
      omega
    by_cases heq : I = []
    · subst I
      have hJ : J.eraseIdx j.val = [] := List.length_eq_zero_iff.mp hl.symm
      rw [hJ, show pole [] [] = 0 by rfl] at hp
      have := (h.matched j 0 (Nat.zero_le _)).2
      rw [show d=i+J[j] by omega, hJ, matched_empty i J[j] M s α β (by omega)]
      simp only [pair, ↓reduceIte]
      ring
    have len := List.length_pos_of_ne_nil heq
    have hh : 0 < pole I (J.eraseIdx j.val) := by unfold pole; omega
    let k := pole I (J.eraseIdx j.val) - 1
    have hk : d = k + (i+J[j]+1) := by omega
    obtain ⟨hlg, hm⟩ := h.matched j k (by omega)
    rw [hk, matched_reduce _ _ _ _ _ _ k s α β ha hb hm,
      ih _ k len hl (by omega) hlg]
    ring

end ZilberPink.Spectrum.Fermion
