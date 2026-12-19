import ZilberPink.ZLWords
import ZilberPink.ZLClear

/-!
# Low height for derivative words of subpower length
-/

namespace ZilberPink.Separation

open MvPolynomial Filter Precision

variable {n : ℕ} {I : Type} {A : I → PolyField n}
    {p : JetRing n} {L : CoeffField} {N B : ℕ}

theorem word_clear (hn : n ≤ B) (hp : ClearPoly L N B p) (hd : p.totalDegree ≤ B)
    (hA : ∀ i j, ClearPoly L N B (A i j)) (hD : ∀ i j, (A i j).totalDegree ≤ B)
    (hS : ∀ i j, (A i j).support.card ≤ B) {v : List I} (hv : v.length ≤ B) :
    ClearPoly L (N^(v.length+1)) (stepHeight B v.length) (word A p v) := by
  induction v with
  | nil => simpa [word,stepHeight] using hp
  | cons i v ih =>
    rw [List.length_cons] at hv ⊢
    have hb : (word A p v).totalDegree ≤ stepDegree B :=
      (word_degree A p hd hD v).trans (Nat.mul_le_mul_right _ (by omega))
    have ht (j : Fin n) : ClearPoly L (N^(v.length+1+1)) (stepHeight B v.length + 2*B + stepDegree B)
        (A i j * pderiv j (word A p v)) := by
      have hg := (hA i j).mul ((ih (by omega)).partialDerivative hb j)
      rw [← pow_succ'] at hg
      exact hg.mono (by have hh := hS i j; omega)
    have hg := ClearPoly.sum Finset.univ fun j _ => ht j
    rw [Finset.card_univ,Fintype.card_fin] at hg
    refine hg.mono ?_
    simp only [stepHeight,Nat.succ_mul]
    omega

variable {l : Filter ℕ} {u b : ℕ → ℕ}

theorem subpower_wordBound (hu : Tendsto u l atTop) (hb : Subpower l b u) (n i : ℕ) :
    Subpower l (fun a => wordBound n (b a) i) u := by
  induction i with
  | zero => exact subpower_const hu 0
  | succ i ih =>
    exact ih.add hu ((((ih.add hu (subpower_const hu 1)).mul hb).add hu (subpower_const hu 2)).pow (4^n))

theorem lowHeight_word [Finite I] {A : ℕ → I → PolyField n} {p : ℕ → JetRing n}
    (hu : Tendsto u l atTop) (hp : LowHeight l u p)
    (hA : ∀ i j, LowHeight l u (fun a => A a i j)) {v : ℕ → List I}
    (hv : Subpower l (fun a => (v a).length) u) :
    LowHeight l u (fun a => word (A a) (p a) (v a)) := by
  let f (a : ℕ) : Option (I × Fin n) → JetRing n := fun ij =>
    ij.elim (p a) (fun ij => A a ij.1 ij.2)
  have hf (ij) : LowHeight l u (fun a => f a ij) := by
    cases ij with
    | none => exact hp
    | some ij => exact hA ij.1 ij.2
  obtain ⟨k,hk,h⟩ := exists_common_budget hu hf
  let B := fun a => n + (v a).length + k a + (k a+1)^n
  have hB : Subpower l B u :=
    (((subpower_const hu n).add hu hv).add hu hk).add hu ((hk.add hu (subpower_const hu 1)).pow n)
  have hT : Subpower l (fun a => stepDegree (B a)) u := (hB.add hu (subpower_const hu 1)).mul hB
  let H := fun a => stepDegree (B a) + stepHeight (B a) (B a)
  have hH : Subpower l H u := hT.add hu (hB.add hu (hB.mul (((subpower_const hu 3).mul hB).add hu hT)))
  refine ⟨_,k,_,hT,hk,(hH.add hu hH).add hu hH,?_⟩
  filter_upwards [h] with a ha
  obtain ⟨K,hK,N,hr,hN,hn,hf'⟩ := ha
  letI := hK
  have hkB : k a ≤ B a := by unfold B; omega
  have hvB : (v a).length ≤ B a := by unfold B; omega
  have hd (ij) : (f a ij).totalDegree ≤ B a := (hf' ij).1.trans hkB
  have hc (ij) : ClearPoly K N (B a) (f a ij) := (hf' ij).2.mono hkB
  have hs (i j) : (A a i j).support.card ≤ B a := by
    refine (support_card_bound _).trans ?_
    rw [Fintype.card_fin]
    refine le_trans ?_ (show (k a+1)^n ≤ B a by unfold B; omega)
    exact Nat.pow_le_pow_left (Nat.succ_le_succ (hf' (some (i,j))).1) n
  have ht := word_clear (A := A a) (p := p a) (by unfold B; omega : n ≤ B a)
    (hc none) (hd none) (fun i j => hc (some (i,j))) (fun i j => hd (some (i,j))) hs hvB
  have ht' : stepHeight (B a) (v a).length ≤ H a := by
    unfold H
    refine le_trans ?_ (Nat.le_add_left ..)
    unfold stepHeight
    gcongr
  have hden : N^((v a).length+1) ≤ 2^(H a) := calc
    _ ≤ (2^(k a))^((v a).length+1) := Nat.pow_le_pow_left hn _
    _ = 2^(((v a).length+1)*k a) := by rw [Nat.mul_comm,pow_mul]
    _ ≤ 2^(H a) := Nat.pow_le_pow_right (by decide)
      ((Nat.mul_le_mul (Nat.succ_le_succ hvB) hkB).trans (Nat.le_add_right ..))
  obtain ⟨q,hq,he,hh⟩ := (ht.mono ht').exists_preimage (pow_pos hN _) hden
  refine ⟨K,inferInstance,hK,algebraMap K ℂ,q,hr,?_,hh,hq⟩
  rw [he]
  exact (word_degree (A a) (p a) (hd none) (fun i j => hd (some (i,j))) (v a)).trans
    (Nat.mul_le_mul_right _ (Nat.succ_le_succ hvB))

end ZilberPink.Separation
