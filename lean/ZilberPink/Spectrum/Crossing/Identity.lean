import ZilberPink.Spectrum.Crossing.Leading
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.List.Sort
import Mathlib.Tactic.Ring
import Mathlib.Data.Finset.Sort

/-!
# Factoring the shifted coefficient through intermediate states

The order of multiplication decides whether the input or output
energy bounds the intermediate state. Each factorization records
that state together with a position in the finite difference.
-/

namespace ZilberPink.Spectrum.Fermion

abbrev Port (E H : ℕ) (s : ℤ) := Fin H × ↥(states ((E:ℤ)+H+2*s).toNat)

def embedState {E M : ℕ} (h : E ≤ M) : ↥(states E) ↪ Cut M where
  toFun α := ⟨α.val, Finset.mem_powerset.mpr ((Finset.mem_powerset.mp
    (Finset.mem_filter.mp α.property).1).trans (Finset.range_mono h))⟩
  inj' _ _ he := Subtype.ext (congrArg (fun γ : Cut M => γ.val) he)

private theorem sum_states {E M : ℕ} (h : E ≤ M) (f : Cut M → ℤ)
    (hf : ∀ γ, E < energy γ.val → f γ = 0) :
    ∑ γ, f γ = ∑ γ, f (embedState h γ) := by
  rw [← Finset.sum_map]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun γ _ hc => hf γ ?_
  by_contra! he
  exact hc (Finset.mem_map.mpr ⟨⟨γ.val, mem_states.mpr he⟩, Finset.mem_univ _, rfl⟩)

private theorem forward_bound {E M : ℕ} (h : E ≤ M) (I J : List ℕ) (r : ℤ) (α β : Cut M)
    (hf : (energy β.val:ℤ) + 2*r + wt J ≤ E) :
    forward M I J r α β = ∑ γ, V M I α (embedState h γ) * Y M J r (embedState h γ) β := by
  rw [forward, Matrix.mul_apply]
  refine sum_states h _ fun γ he => ?_
  rw [Y, mask_apply, if_neg (by omega), mul_zero]

private theorem backward_bound {E M : ℕ} (h : E ≤ M) (I J : List ℕ) (r : ℤ) (α β : Cut M)
    (hf : (energy α.val:ℤ) - 2*r - wt J ≤ E) :
    backward M I J r α β = sgn (I.length*J.length) *
      ∑ γ, V M I (embedState h γ) β * Y M J r α (embedState h γ) := by
  rw [backward, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply]
  congr 1
  rw [sum_states h _ (fun γ he => by rw [Y, mask_apply, if_neg (by omega), zero_mul])]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- Fix just the length and index sum of the column list. Every
admissible row then uses the same two intermediate spaces. -/
theorem cross_factors (E H M : ℕ) (s : ℤ) (hM : (E:ℤ)+H+2*|s| ≤ M)
    (hc : ∀ (I J : List ℕ), 0 < I.length → I.length = J.length → wt I ≤ H → wt J ≤ H →
      ∀ α β : Cut M, energy α.val ≤ E → energy β.val ≤ E →
        diff (I.sum+J.sum+I.length-1) (fun r => gap M I J r α β) s = pair I J * (1 : Mat M) α β)
    (m n : ℕ) :
    ∃ (L R : List ℕ → ↥(states E) → Port E H s → ℤ)
      (L' R' : List ℕ → ↥(states E) → Port E H (-s) → ℤ),
      ∀ I J : List ℕ, 0 < I.length → I.length = m → J.length = m → J.sum = n →
        wt I ≤ H → wt J ≤ H → ∀ α β : ↥(states E),
          pair I J * (if α = β then 1 else 0) =
            (∑ u, L I α u * R J β u) + ∑ v, L' I β v * R' J α v := by
  have h₀ : E ≤ M := by have := abs_nonneg s; omega
  have hp : ((E:ℤ)+H+2*s).toNat ≤ M := by have := le_abs_self s; omega
  have hm : ((E:ℤ)+H+2*(-s)).toNat ≤ M := by have := neg_le_abs s; omega
  let t := embedState h₀
  let d (I : List ℕ) := I.sum + n + I.length - 1
  refine ⟨fun I α u => diffCoeff (d I) u.1 * V M I (t α) (embedState hp u.2),
    fun J β u => Y M J (s-u.1.val) (embedState hp u.2) (t β),
    fun I β v => -(diffCoeff (d I) v.1 * sgn (I.length*m)) * V M I (embedState hm v.2) (t β),
    fun J α v => Y M J (s-v.1.val) (t α) (embedState hm v.2), ?_⟩
  intro I J hi hil hjl hjs hI hJ α β
  have ha : energy (t α).val ≤ E := mem_states.mp α.property
  have hb : energy (t β).val ≤ E := mem_states.mp β.property
  have h := hc I J hi (hil.trans hjl.symm) hI hJ (t α) (t β) ha hb
  rw [hjs, Matrix.one_apply] at h
  simp only [t.injective.eq_iff] at h
  have hl : 2 * (d I + 1) = wt I + wt J := by unfold d wt; omega
  rw [← h, diff_expand (d I) H _ s (by omega), ← Fin.sum_univ_eq_sum_range,
    Fintype.sum_prod_type, Fintype.sum_prod_type, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hk : d I < k.val
  · simp [diffCoeff_of_gt hk]
  have hplus := forward_bound hp I J (s-k.val) (t α) (t β) (by omega)
  have hminus := backward_bound hm I J (s-k.val) (t α) (t β) (by omega)
  rw [gap, Matrix.sub_apply, hplus, hminus, hjl]
  simp only [mul_assoc, ← Finset.mul_sum]
  ring

end ZilberPink.Spectrum.Fermion

/-!
## Integral inversion of the fermion pairing

Forward differences in the first row replace the shifted Pascal
coefficients by ordinary binomial coefficients. A column at least
as large as the leading index leaves a tail within the smaller
weight bound. At equality, increasing order identifies the column.
-/

namespace ZilberPink.Spectrum.Fermion

private theorem difference_row (i : ℕ) : ∃ b : Fin (i+1) → ℤ, ∀ s j : ℕ,
    ∑ u, b u * ((s + u.val + j).choose (s + u.val) : ℤ) = (s+j).choose (s+i) := by
  induction i with
  | zero => exact ⟨fun _ => 1, by simp⟩
  | succ i ih =>
    obtain ⟨b, hb⟩ := ih
    let f : Fin (i+1+1) → ℤ := Fin.cons 0 b
    let g : Fin (i+1+1) → ℤ := Fin.snoc b 0
    refine ⟨fun u => f u - g u, fun s j => ?_⟩
    simp only [sub_mul, Finset.sum_sub_distrib]
    rw [Fin.sum_univ_succ (fun u => f u * _), Fin.sum_univ_castSucc (fun u => g u * _)]
    simp only [f, g, Fin.cons_zero, Fin.cons_succ, Fin.snoc_last, Fin.snoc_castSucc,
      Fin.val_succ, Fin.val_castSucc, zero_mul, zero_add, add_zero]
    have he (u : Fin (i+1)) : s + (u.val + 1) = s + 1 + u.val := by omega
    simp only [he, hb]
    rw [show s+1+j = (s+j)+1 by omega, show s+1+i = (s+i)+1 by omega, Nat.choose_succ_succ]
    simp [Nat.add_assoc]

private theorem head_row (i : ℕ) : ∃ b : Fin (i+1) → ℤ, ∀ U J : List ℕ,
    (∑ u, (sgn U.length * b u) * pair (u.val :: U) J) =
      ∑ j : Fin J.length, sgn j.val * (J[j].choose i : ℤ) * pair U (J.eraseIdx j.val) := by
  obtain ⟨b, hb⟩ := difference_row i
  refine ⟨fun u => sgn u.val * b u, fun U J => ?_⟩
  have he (u : Fin (i+1)) :
      sgn U.length * (sgn u.val * b u) * (sgn U.length * sgn u.val) = b u := by
    calc
      _ = (sgn U.length * sgn U.length) * (sgn u.val * sgn u.val) * b u := by ring
      _ = _ := by simp
  calc
    _ = ∑ u, ∑ j : Fin J.length, (b u * ((u.val+J[j]).choose u.val : ℤ)) *
          (sgn j.val * pair U (J.eraseIdx j.val)) := by
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [pair, ← mul_assoc, he, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      have h := hb 0 J[j]
      simp only [zero_add] at h
      rw [← Finset.sum_mul, h]
      ring

private theorem delta_row (i : ℕ) (I J : List ℕ) (H : List ℕ → ℤ)
    (hI : (i::I).Pairwise (· < ·)) (hJ : J.Pairwise (· < ·))
    (hl : J.length = (i::I).length) (hw : wt J ≤ wt (i::I))
    (hH : ∀ L : List ℕ, L.Pairwise (· < ·) → L.length = I.length → wt L ≤ wt I →
      H L = if I = L then 1 else 0) :
    (∑ j : Fin J.length, sgn j.val * (J[j].choose i : ℤ) * H (J.eraseIdx j.val)) =
      if i::I = J then 1 else 0 := by
  have only_head (j : Fin J.length)
      (hn : sgn j.val * (J[j].choose i : ℤ) * H (J.eraseIdx j.val) ≠ 0) : i::I = J ∧ j.val = 0 := by
    have hj : i ≤ J[j] := by
      by_contra! h
      apply hn
      rw [Nat.choose_eq_zero_of_lt h, Nat.cast_zero, mul_zero, zero_mul]
    have he := wt_erase J j
    rw [wt_cons] at hw
    have hr : (J.eraseIdx j.val).length = I.length := by
      have := List.length_eraseIdx_add_one j.isLt
      simp only [List.length_cons] at hl
      omega
    have h := hH _ (hJ.sublist (List.eraseIdx_sublist J j.val)) hr (by omega)
    have hh : I = J.eraseIdx j.val := by
      by_contra hne
      rw [h, if_neg hne, mul_zero] at hn
      exact hn rfl
    rw [← hh] at he
    have hv : J[j] = i := by omega
    have hp := List.getElem_cons_eraseIdx_perm j.isLt
    change (J[j] :: J.eraseIdx j.val).Perm J at hp
    rw [hv, ← hh] at hp
    have heq : i::I = J := hp.eq_of_pairwise' hI hJ
    subst J
    have := hI.nodup.get_inj_iff.mp (show (i::I).get j = (i::I).get 0 from hv)
    exact ⟨rfl, congrArg Fin.val this⟩
  by_cases he : i::I = J
  · subst J
    rw [if_pos rfl, Fintype.sum_eq_single (0 : Fin (i::I).length)]
    · simp [hH I hI.tail rfl le_rfl]
    intro j hj
    by_contra hn
    exact hj (Fin.ext (only_head j hn).2)
  rw [if_neg he]
  exact Finset.sum_eq_zero fun j _ => not_ne_iff.mp (fun hn => he (only_head j hn).1)

/-- An integral combination of rows of the same length and no larger
weight isolates each increasing list among such columns. -/
theorem pair_inverse (I : List ℕ) (hI : I.Pairwise (· < ·)) :
    ∃ (S : Finset (List ℕ)) (a : List ℕ → ℤ), (∀ U ∈ S, U.length = I.length ∧ wt U ≤ wt I) ∧
      ∀ J : List ℕ, J.Pairwise (· < ·) → J.length = I.length → wt J ≤ wt I →
        ∑ U ∈ S, a U * pair U J = if I = J then 1 else 0 := by
  induction I with
  | nil =>
    refine ⟨{[]}, fun _ => 1, by simp, fun J _ _ _ => ?_⟩
    simp [pair, eq_comm]
  | cons i I ih =>
    obtain ⟨S, a, hS, ha⟩ := ih hI.tail
    obtain ⟨b, hb⟩ := head_row i
    let g := fun z : List ℕ × Fin (i+1) => z.2.val :: z.1
    have hg : Function.Injective g := by
      intro x y h
      exact Prod.ext (List.cons.inj h).2 (Fin.ext (List.cons.inj h).1)
    let f := fun z : List ℕ × Fin (i+1) => a z.1 * (sgn z.1.length * b z.2)
    let c := f ∘ Function.invFun g
    have hc z : c (g z) = f z := congrArg f (Function.leftInverse_invFun hg z)
    refine ⟨(S ×ˢ Finset.univ).image g, c, ?_, fun J hJ hl hw => ?_⟩
    · intro V hV
      obtain ⟨⟨U, u⟩, hu, rfl⟩ := Finset.mem_image.mp hV
      obtain ⟨h₁, h₂⟩ := hS U (Finset.mem_product.mp hu).1
      simp only [g, List.length_cons, wt_cons, h₁, true_and]
      omega
    have hd := delta_row i I J (fun L => ∑ U ∈ S, a U * pair U L) hI hJ hl hw ha
    rw [← hd, Finset.sum_image hg.injOn, Finset.sum_product]
    simp only [hc]
    calc
      _ = ∑ U ∈ S, a U * ∑ u, (sgn U.length * b u) * pair (u.val::U) J := by
        simp only [f, g, Finset.mul_sum, mul_assoc]
      _ = _ := by
        simp only [hb, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

end ZilberPink.Spectrum.Fermion

/-!
## Integral crossing on bounded energy states

The two extra flags record the length and index sum of the
terminal state. Within each flag the pairing is inverted in the
first list. Its inverse may use lighter rows of the same length.
-/

namespace ZilberPink.Spectrum.Fermion

abbrev NonemptyState (H : ℕ) := ↥((states H).erase ∅)
abbrev Bridge (E H : ℕ) (s : ℤ) := Fin (H+1) × Fin (H+1) × Port E H s

variable {H : ℕ}

private def word (I : NonemptyState H) := I.val.sort (· ≤ ·)

private theorem word_inj : Function.Injective (word (H := H)) := by
  intro I J h
  apply Subtype.ext
  simpa [word] using congrArg List.toFinset h

private theorem word_sorted (I : NonemptyState H) : (word I).Pairwise (· < ·) :=
  I.val.sortedLT_sort.pairwise

private theorem word_pos (I : NonemptyState H) : 0 < (word I).length := by
  rw [word, Finset.length_sort, Finset.card_pos, Finset.nonempty_iff_ne_empty]
  exact (Finset.mem_erase.mp I.2).1

private theorem word_bound (I : NonemptyState H) : wt (word I) ≤ H := by
  have hs : (word I).sum = ∑ i ∈ I.val, i := by
    rw [word, ← Multiset.sum_coe, Finset.sort_eq, Finset.sum_val]
    rfl
  have he : wt (word I) = energy I.val := by
    rw [wt, hs, word, Finset.length_sort, energy, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp
  rw [he]
  exact mem_states.mp (Finset.mem_erase.mp I.2).2

private def tag (I : NonemptyState H) : Fin (H+1) × Fin (H+1) :=
  let h := word_bound I
  (⟨(word I).length, by unfold wt at h; omega⟩, ⟨(word I).sum, by unfold wt at h; omega⟩)

private def flag {Z : Type} (i : Fin (H+1) × Fin (H+1)) (f : Z → ℤ)
    (t : Fin (H+1) × Fin (H+1) × Z) := if (t.1, t.2.1) = i then f t.2.2 else 0

private theorem flag_sum {Z : Type} [Fintype Z] (i j : Fin (H+1) × Fin (H+1)) (f g : Z → ℤ) :
    ∑ t, flag i f t * flag j g t = if i = j then ∑ z, f z * g z else 0 := by
  rw [Fintype.sum_prod_type, Fintype.sum_eq_single i.1]
  · rw [Fintype.sum_prod_type, Fintype.sum_eq_single i.2]
    · by_cases h : i = j <;> simp [flag, h]
    intro b hb
    simp [flag, Prod.ext_iff, hb]
  intro a ha
  simp [flag, Prod.ext_iff, ha]

private theorem across_sum {Z : Type} [Fintype Z] (S : Finset (List ℕ))
    (a : List ℕ → ℤ) (f : List ℕ → Z → ℤ) (g : Z → ℤ) :
    (∑ t, (∑ U ∈ S, a U * f U t) * g t) = ∑ U ∈ S, a U * ∑ t, f U t * g t := by
  simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

theorem crossing_of_factors (E H : ℕ) (s : ℤ)
    (hf : ∀ m n : ℕ,
      ∃ (L R : List ℕ → ↥(states E) → Port E H s → ℤ)
        (L' R' : List ℕ → ↥(states E) → Port E H (-s) → ℤ),
        ∀ I J : List ℕ, 0 < I.length → I.length = m → J.length = m → J.sum = n →
          wt I ≤ H → wt J ≤ H → ∀ α β : ↥(states E),
            pair I J * (if α = β then 1 else 0) =
              (∑ u, L I α u * R J β u) + ∑ v, L' I β v * R' J α v) :
    ∃ (L R : NonemptyState H → ↥(states E) → Bridge E H s → ℤ)
      (L' R' : NonemptyState H → ↥(states E) → Bridge E H (-s) → ℤ),
      ∀ I J α β, (∑ u, L I α u * R J β u) + (∑ v, L' I β v * R' J α v) =
        if I = J ∧ α = β then 1 else 0 := by
  choose L R P Q he using hf
  choose S a hS ha using fun I : NonemptyState H => pair_inverse (word I) (word_sorted I)
  let left {Z : Type} (A : ℕ → ℕ → List ℕ → ↥(states E) → Z → ℤ)
      (I : NonemptyState H) (α : ↥(states E)) :=
    flag (tag I) (fun t => ∑ U ∈ S I, a I U * A (tag I).1 (tag I).2 U α t)
  let right {Z : Type} (A : ℕ → ℕ → List ℕ → ↥(states E) → Z → ℤ)
      (J : NonemptyState H) (β : ↥(states E)) :=
    flag (tag J) (A (tag J).1 (tag J).2 (word J) β)
  refine ⟨left L, right R, left P, right Q, fun I J α β => ?_⟩
  simp only [left, right, flag_sum]
  by_cases h : tag I = tag J
  swap
  · have hne : I ≠ J := fun e => h (congrArg tag e)
    simp [h, hne]
  have hm : (word J).length = (word I).length := congrArg (fun t => t.1.val) h.symm
  have hn : (word J).sum = (word I).sum := congrArg (fun t => t.2.val) h.symm
  have hw : wt (word J) ≤ wt (word I) := by simp [wt, hm, hn]
  rw [if_pos h, if_pos h, ← h, across_sum, across_sum, ← Finset.sum_add_distrib]
  calc
    _ = ∑ U ∈ S I, (a I U * pair U (word J)) * (if α = β then 1 else 0) := by
      refine Finset.sum_congr rfl fun U hU => ?_
      obtain ⟨hl, hv⟩ := hS I U hU
      have ht := he (tag I).1 (tag I).2 U (word J) (hl.symm ▸ word_pos I) hl hm hn
        (hv.trans (word_bound I)) (word_bound J) α β
      rw [← mul_add, ← ht, mul_assoc]
    _ = _ := by
      rw [← Finset.sum_mul, ha I (word J) (word_sorted J) hm hw]
      simp only [word_inj.eq_iff, ite_and, ite_mul, one_mul, zero_mul]

end ZilberPink.Spectrum.Fermion

/-!
## Shifted crossing over the integers

This is the finite integral form of Theorem 4.1 in OpenAI,
*Euclidean geometry in the asymptotic spectrum of tensors*.
The crossing construction is due to Anthropic, and the integral
fermionic construction to Khoruzhii.

The two arrays factor across different cuts. The intermediate
energy bounds for the two cuts are shifted in opposite directions.
-/

namespace ZilberPink.Spectrum.Fermion

theorem crossing (E H : ℕ) (s : ℤ) :
    ∃ (L R : NonemptyState H → ↥(states E) → Bridge E H s → ℤ)
      (L' R' : NonemptyState H → ↥(states E) → Bridge E H (-s) → ℤ),
      ∀ I J α β, (∑ u, L I α u * R J β u) + (∑ v, L' I β v * R' J α v) =
        if I = J ∧ α = β then 1 else 0 := by
  let M := E + 4*H + 2*s.natAbs + 1
  have hM : (E:ℤ) + 4*H + 2*|s| < M := by simp [M]
  apply crossing_of_factors
  apply cross_factors E H M s (by omega)
  intro I J hn he hi hj α β ha hb
  have hm : pole I J = I.sum + J.sum + I.length := by simp [pole, he]
  have hbnd : pole I J ≤ H := by unfold wt at hi hj; omega
  apply coeff_pair I J _ hn he (by omega) _ α β ha hb
  unfold enough
  have := abs_nonneg s
  omega

end ZilberPink.Spectrum.Fermion
