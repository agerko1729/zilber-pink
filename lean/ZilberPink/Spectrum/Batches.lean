import ZilberPink.Spectrum.Labels
import ZilberPink.Spectrum.Reassembly
import Mathlib.Logic.Equiv.Sum

/-!
# Reading a tensor power in batches

The positions of a larger power consist of original and auxiliary
positions. Unpacking a local map on the batches sums over its
common labels and the auxiliary input array.
-/

namespace ZilberPink.Spectrum
noncomputable section
variable {n k m j c : ℕ}

def batchWord {X : Type} (E : Fin n ⊕ Fin k ≃ Fin m × Fin j)
    (x : Fin n → X) (z : Fin k → X) (l : Fin m) (s : Fin j) : X :=
  Sum.elim x z (E.symm (l, s))

namespace Raw
variable {ι : Type} {K : Type*} [Field K] {A B : Raw ι K}
  (E : Fin n ⊕ Fin k ≃ Fin m × Fin j)

def batchIndex (x : (A.power n).Index) (z : (A.power k).Index) :
    ((A.power j).power m).Index := fun i => batchWord E (x i) (z i)

private def batchEquiv (A : Raw ι K) :
    (A.power k).Index × (A.power n).Index ≃ ((A.power j).power m).Index where
  toFun y := batchIndex E y.2 y.1
  invFun y := (fun i s => y i (E (.inr s)).1 (E (.inr s)).2,
    fun i l => y i (E (.inl l)).1 (E (.inl l)).2)
  left_inv y := by
    apply Prod.ext <;> funext i s <;> simp [batchIndex, batchWord]
  right_inv y := by
    funext i l s
    simp only [batchIndex, batchWord]
    cases ht : E.symm (l, s) with
    | inl t => rw [Sum.elim_inl]; simp [← ht]
    | inr t => rw [Sum.elim_inr]; simp [← ht]

theorem val_batch (x : (A.power n).Index) (z : (A.power k).Index) :
    ((A.power j).power m).val (batchIndex E x z) = (A.power n).val x * (A.power k).val z := by
  let g (q : Fin m × Fin j) := A.val (fun i => Sum.elim (x i) (z i) (E.symm q))
  change (∏ l, ∏ s, g (l, s)) = _
  rw [← Fintype.prod_prod_type, ← E.prod_comp, Fintype.prod_sum_type]
  simp only [g, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr]
  rfl

variable [Fintype ι] [DecidableEq ι]

def pullMaps (L : Maps (A.power j) ((diagonal c).times (B.power j)) m)
    (z : (A.power k).Index) (t : Fin m → Fin c) (v : (B.power k).Index) : Maps A B n :=
  fun i x y => L i (batchWord E x (z i)) (fun l => (t l, batchWord E y (v i) l))

private theorem eval_labels (B : Raw ι K) (l : ∀ i, (Fin m → Fin c × B.site i) → K) :
    (((diagonal c).times B).power m).eval l =
      ∑ t : Fin m → Fin c, ∑ y : (B.power m).Index,
        (∏ i, l i (fun s => (t s, y i s))) * (B.power m).val y := by
  let D : Raw ι K := diagonal c
  let e : (B.power m).Index × (D.power m).Index ≃ ((D.times B).power m).Index :=
    { toFun := fun y i s => (y.2 i s, y.1 i s)
      invFun := fun x => (fun i s => (x i s).2, fun i s => (x i s).1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  trans ∑ y : (B.power m).Index, (D.power m).eval
    (fun i t => l i (fun s => (t s, y i s))) * (B.power m).val y
  · unfold eval
    rw [← e.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun t _ => ?_
    change _ * (∏ s, D.val (fun i => t i s) * B.val (fun i => y i s)) = _
    rw [Finset.prod_mul_distrib, ← mul_assoc]
    rfl
  simp only [D, eval_diagonal_power, Finset.sum_mul]
  rw [Finset.sum_comm]

theorem response_batch (L : Maps (A.power j) ((diagonal c).times (B.power j)) m)
    (x : (A.power n).Index) (z : (A.power k).Index) :
    response L (batchIndex E x z) =
      ∑ t, ∑ v, (B.power k).val v * response (pullMaps E L z t v) x := by
  unfold response
  rw [eval_labels]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← (batchEquiv E B).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [eval, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  change (∏ i, (pullMaps E L z t v i (x i) (y i) : K)) *
      ((B.power j).power m).val (batchIndex E y v) = _
  rw [val_batch, ← mul_assoc, mul_comm]

end Raw
end
end ZilberPink.Spectrum

/-!
## Batching a prescribed partition

Pad each original block separately. A union of padded blocks
contains original positions, so removing the padding gives
nonempty blocks even after a further coarsening.
-/

namespace ZilberPink.Spectrum
open scoped NumberField
noncomputable section

namespace Blocks
open private from_labels from ZilberPink.Spectrum.Reassembly
variable {n k m j : ℕ}

private theorem round_size (l j : ℕ) (hl : 0 < l) (hj : 0 < j) :
    ∃ a b : ℕ, 0 < a ∧ a ≤ l ∧ b ≤ j ∧ l + b = a * j := by
  have h₁ := Nat.mod_add_div (l - 1) j
  have h₂ := Nat.mod_lt (l - 1) hj
  have h₃ := Nat.div_le_self (l - 1) j
  refine ⟨(l - 1) / j + 1, j - ((l - 1) % j + 1), Nat.succ_pos _, by omega, Nat.sub_le .., ?_⟩
  rw [add_mul, one_mul, mul_comm ((l - 1) / j)]
  omega

private theorem padded (P : Blocks n) (hj : 0 < j) :
    ∃ k m : ℕ, m ≤ n ∧ k ≤ P.q * j ∧ n + k = m * j ∧
      ∃ (Q : Blocks m) (E : Fin n ⊕ Fin k ≃ Fin m × Fin j) (v : Fin P.q ≃ Fin Q.q),
        (∀ l, Q.length (v l) ≤ P.length l) ∧
        ∀ x, (Q.pos.symm (E (.inl x)).1).1 = v (P.pos.symm x).1 := by
  choose a b ha hl hb he using fun l => round_size (P.length l) j (P.nonempty l) hj
  let m := ∑ l, a l
  let k := ∑ l, b l
  have hm : m ≤ n := by
    refine (Finset.sum_le_sum (fun l _ => hl l)).trans_eq ?_
    simpa only [Fintype.card_sigma, Fintype.card_fin] using Fintype.card_congr P.pos
  have hk : k ≤ P.q * j := by
    simpa only [Finset.sum_const, Finset.card_fin, smul_eq_mul] using
      Finset.sum_le_sum (s := Finset.univ) (fun l _ => hb l)
  let f : (Σ l, Fin (a l)) ≃ Fin m := Fintype.equivOfCardEq (by simp [m])
  let g : Fin k ≃ (Σ l, Fin (b l)) := Fintype.equivOfCardEq (by simp [k])
  let w (l) : Fin (P.length l) ⊕ Fin (b l) ≃ Fin (a l) × Fin j :=
    Fintype.equivOfCardEq (by simpa using he l)
  let Q : Blocks m := ⟨P.q, a, f, ha⟩
  let E : Fin n ⊕ Fin k ≃ Fin m × Fin j :=
    (P.pos.symm.sumCongr g).trans ((Equiv.sigmaSumDistrib _ _).symm.trans
      ((Equiv.sigmaCongrRight w).trans ((Equiv.sigmaProdDistrib _ _).symm.trans (f.prodCongr (Equiv.refl _)))))
  refine ⟨k, m, hm, hk, by simpa using Fintype.card_congr E, Q, E, Equiv.refl _, hl, fun x => ?_⟩
  obtain ⟨⟨l, t⟩, rfl⟩ := P.pos.surjective x
  simp [Q, E, Sigma.map]

private theorem in_group (P : Blocks n) {l : Fin P.q} {x : Fin n} (h : (P.pos.symm x).1 = l) :
    ∃ t, P.pos ⟨l, t⟩ = x := by
  subst l
  exact ⟨(P.pos.symm x).2, P.pos.apply_symm_apply x⟩

private theorem unpad (P : Blocks n) (Q R : Blocks m) (E : Fin n ⊕ Fin k ≃ Fin m × Fin j)
    (v : Fin P.q ≃ Fin Q.q) (hE : ∀ x, (Q.pos.symm (E (.inl x)).1).1 = v (P.pos.symm x).1)
    {s : List (List (Fin n))} (hs : P.coarsens s) (hR : R.coarsens Q.seeds) :
    ∃ (S : Blocks n) (e : Fin S.q ≃ Fin R.q), S.coarsens s ∧
      (∀ l, S.length l ≤ R.length (e l) * j) ∧
      ∀ l (a : Fin (R.length (e l))) (b : Fin j), ∃ t : Fin (S.length l) ⊕ Fin k,
        Sum.map (fun x => S.pos ⟨l, x⟩) id t = E.symm (R.pos ⟨e l, a⟩, b) := by
  let f := fun x => (R.pos.symm (E (.inl x)).1).1
  have hf (x) : f x = Q.parent R (v (P.pos.symm x).1) := by
    rw [← hE, Q.parent_eq R hR]
  have hu : Function.Surjective f := by
    intro l
    let y := R.pos ⟨l, ⟨0, R.nonempty l⟩⟩
    let t := v.symm (Q.pos.symm y).1
    refine ⟨P.pos ⟨t, ⟨0, P.nonempty t⟩⟩, ?_⟩
    rw [hf, P.pos.symm_apply_apply]
    change Q.parent R (v (v.symm _)) = l
    rw [v.apply_symm_apply, Q.parent_eq R hR]
    simp [y]
  obtain ⟨S, e, he, _⟩ := from_labels f hu
  refine ⟨S, e, ?_, ?_, ?_⟩
  · intro a ha x hx y hy
    apply e.injective
    rw [he, he, hf, hf, hs a ha x hx y hy]
  · intro l
    let g := fun t : Fin (S.length l) => E (.inl (S.pos ⟨l, t⟩))
    have hg (t) : ∃ a, R.pos ⟨e l, a⟩ = (g t).1 := by
      apply R.in_group
      change f (S.pos ⟨l, t⟩) = _
      rw [← he, S.pos.symm_apply_apply]
    choose a ha using hg
    have hi : Function.Injective (fun t => (a t, (g t).2)) := by
      intro x y h
      obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
      have hh : g x = g y := Prod.ext (by rw [← ha, ← ha, h₁]) h₂
      exact eq_of_heq (Sigma.mk.inj (S.pos.injective (Sum.inl.inj (E.injective hh)))).2
    simpa using Fintype.card_le_of_injective _ hi
  intro l a b
  cases ht : E.symm (R.pos ⟨e l, a⟩, b) with
  | inr t => exact ⟨.inr t, rfl⟩
  | inl x =>
    have h : (S.pos.symm x).1 = l := by
      apply e.injective
      rw [he]
      simp [f, ← ht]
    obtain ⟨t, rfl⟩ := S.in_group h
    exact ⟨.inl t, rfl⟩

end Blocks

namespace Raw

/-- Choose the batching before the comparison. Every factored map on
the batches restricts to a factored map on the original positions. -/
theorem batch_layout (ι : Type) (K : Type*) [Fintype ι] [DecidableEq ι] [Field K] {n j : ℕ} (P : Blocks n) (hj : 0 < j) :
    ∃ k m : ℕ, m ≤ n ∧ k ≤ P.q * j ∧ n + k = m * j ∧
      ∃ (Q : Blocks m) (E : Fin n ⊕ Fin k ≃ Fin m × Fin j),
        (∀ d, (∀ l, P.length l ≤ d) → ∀ l, Q.length l ≤ d) ∧
        ∀ (s : List (List (Fin n))) d F {c : ℕ} {A B : Raw ι K}
          (L : Maps (A.power j) ((diagonal c).times (B.power j)) m),
            P.coarsens s → Factors Q.seeds d F L →
            ∀ z t v, Factors s (d * j) F (pullMaps E L z t v) := by
  obtain ⟨k, m, hm, hk, hn, Q, E, u, hl, hu⟩ := Blocks.padded P hj
  refine ⟨k, m, hm, hk, hn, Q, E, ?_, ?_⟩
  · intro d hd l
    obtain ⟨i, rfl⟩ := u.surjective l
    exact (hl i).trans (hd i)
  rintro s d F c A B L hs ⟨R, hR, hd, M, hM, rfl⟩ z t v
  obtain ⟨S, e, hS, hlen, hf⟩ := Blocks.unpad P Q R E u hu hs hR
  choose f hf using hf
  let g {X : Type} (l : Fin S.q) (x : Fin (S.length l) → X) (y : Fin k → X)
      (a : Fin (R.length (e l))) (b : Fin j) := Sum.elim x y (f l a b)
  have hg {X : Type} (l : Fin S.q) (x : Fin n → X) (y : Fin k → X) (a : Fin (R.length (e l))) :
      batchWord E x y (R.pos ⟨e l, a⟩) = g l (fun r => x (S.pos ⟨l, r⟩)) y a := by
    funext b
    unfold batchWord g
    rw [← hf]
    cases f l a b <;> rfl
  let N (l : Fin S.q) : Maps A B (S.length l) := fun i x y =>
    M (e l) i (g l x (z i)) (fun a => (t (R.pos ⟨e l, a⟩), g l y (v i) a))
  refine ⟨S, hS, fun l => (hlen l).trans (Nat.mul_le_mul_right j (hd (e l))),
    N, fun l i x y => hM .., ?_⟩
  funext i x y
  unfold pullMaps assemble
  rw [← e.prod_comp]
  refine Finset.prod_congr rfl fun l _ => ?_
  simp only [N, hg]

end Raw
end
end ZilberPink.Spectrum
