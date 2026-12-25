import ZilberPink.Spectrum.Grouping

/-!
# Replacing a marked index with two auxiliary indices

The coefficient array acts on one index of the original tensor.
Its other two indices are placed at the ends of a shared label.
-/

namespace ZilberPink.Spectrum
noncomputable section
variable {ι τ : Type} {K : Type*} [DecidableEq ι] [Field K] [Fintype τ] [DecidableEq τ]

def Raw.child (T : Raw ι K) (p : ι) {R : ℕ} (C : T.site p → T.site p → Fin R → Fin R → K) :
    Raw (ι ⊕ Bool) K where
  site := Sum.elim T.site (fun _ => Fin R)
  finite := Sum.rec T.finite (fun _ => (inferInstance : Fintype (Fin R)))
  val x := ∑ y, C (x (.inl p)) y (x (.inr false)) (x (.inr true)) *
    T.val (Function.update (fun i => x (.inl i)) p y)

def Tensor.link (a b : τ) (R : ℕ) : Tensor τ K :=
  Tensor.place (fun i : Bool => if i then b else a) (R : Tensor Bool K)

end
end ZilberPink.Spectrum

/-! ## Placing a product of tensors on separate lists of legs -/

namespace ZilberPink.Spectrum
noncomputable section
variable {ι τ υ : Type} {K : Type*} [Field K]

namespace Raw

def external (A : Raw ι K) (B : Raw τ K) : Raw (ι ⊕ τ) K where
  site := Sum.elim A.site B.site
  finite := Sum.rec A.finite B.finite
  val x := A.val (fun i => x (.inl i)) * B.val (fun j => x (.inr j))

variable [Fintype ι] [DecidableEq ι] [Fintype τ] [DecidableEq τ] [Fintype υ] [DecidableEq υ]

theorem merge_external (f : ι → υ) (g : τ → υ) (A : Raw ι K) (B : Raw τ K) :
    (merge (Sum.elim f g) (A.external B)).Same ((merge f A).times (merge g B)) := by
  constructor
  · exact restr_of_val (fun j x => (fun i => x ⟨.inl i, i.2⟩, fun k => x ⟨.inr k, k.2⟩)) fun _ => rfl
  let h (j : υ) (x : ((merge f A).times (merge g B)).site j) :
      (merge (Sum.elim f g) (A.external B)).site j
    | ⟨.inl i, hi⟩ => x.1 ⟨i, hi⟩
    | ⟨.inr k, hk⟩ => x.2 ⟨k, hk⟩
  exact restr_of_val h fun _ => rfl

/-- An entrywise sum after relabeling is a restriction of the direct sum. -/
theorem restr_of_sum {A B C : Raw ι K} (f : ∀ i, A.site i → B.site i) (g : ∀ i, A.site i → C.site i)
    (h : ∀ x, A.val x = B.val (fun i => f i (x i)) + C.val (fun i => g i (x i))) :
    A.Restr (B.plus C) := by
  classical
  let M (i : ι) (x : A.site i) : (B.plus C).site i → K :=
    Sum.elim (fun y => if y = f i x then 1 else 0) (fun z => if z = g i x then 1 else 0)
  refine ⟨M, fun x => ?_⟩
  change A.val x = (B.plus C).eval (fun i => M i (x i))
  rw [eval_plus, h, ← eval_delta B, ← eval_delta C]
  rfl

end Raw

namespace Tensor
variable [Fintype ι] [DecidableEq ι] [Fintype τ] [DecidableEq τ] [Fintype υ] [DecidableEq υ]

theorem place_external (f : ι → υ) (g : τ → υ) (A : Raw ι K) (B : Raw τ K) :
    place (Sum.elim f g) (ofRaw (A.external B)) = place f (ofRaw A) * place g (ofRaw B) :=
  eq_iff.mpr (Raw.merge_external f g A B)

end Tensor
end
end ZilberPink.Spectrum

/-!
## Recovering a tensor and a shared label from two children

When their coefficient matrices sum to the identity, the
entrywise sum of the children is the original array times
the shared label. Local addition recovers it from a direct sum.
-/

namespace ZilberPink.Spectrum
noncomputable section
variable {ι τ : Type} {K : Type*} [Field K] [Fintype ι] [DecidableEq ι]
  [Fintype τ] [DecidableEq τ]

namespace Raw
open private diagonal_entry from ZilberPink.Spectrum.Semiring

private theorem diagonal_bool {R : ℕ} (z : Bool → Fin R) :
    (diagonal R : Raw Bool K).val z = if z false = z true then 1 else 0 := by
  rw [← diagonal_entry (K := K) false]
  exact congrArg _ (funext fun i => by cases i <;> rfl)

open Classical in
theorem child_sum (T : Raw ι K) (p : ι) {R : ℕ} (C D : T.site p → T.site p → Fin R → Fin R → K)
    (h : ∀ x y l r, C x y l r + D x y l r = if x = y ∧ l = r then 1 else 0) :
    (T.external (diagonal R : Raw Bool K)).Restr ((T.child p C).plus (T.child p D)) := by
  refine restr_of_sum (fun _ x => x) (fun _ x => x) fun z => ?_
  let x : T.Index := fun i => z (.inl i)
  let b : Bool → Fin R := fun i => z (.inr i)
  change T.val x * (diagonal R).val b =
    (∑ y, C (x p) y (b false) (b true) * T.val (Function.update x p y)) +
    (∑ y, D (x p) y (b false) (b true) * T.val (Function.update x p y))
  rw [diagonal_bool, ← Finset.sum_add_distrib]
  simp [← add_mul, h, ite_and, mul_ite, ite_mul]

end Raw

open Classical in
theorem Tensor.child_sum (T : Raw ι K) (p : ι) (g : ι → τ) (a b : τ) {R : ℕ}
    (C D : T.site p → T.site p → Fin R → Fin R → K)
    (h : ∀ x y l r, C x y l r + D x y l r = if x = y ∧ l = r then 1 else 0) :
    place g (ofRaw T) * link a b R ≤
      place (Sum.elim g (fun t : Bool => if t then b else a)) (ofRaw (T.child p C)) +
      place (Sum.elim g (fun t : Bool => if t then b else a)) (ofRaw (T.child p D)) := by
  let f := fun t : Bool => if t then b else a
  have hm := place_mono (Sum.elim g f) (restricts.mpr (T.child_sum p C D h))
  rw [place_external, diagonal, plus] at hm
  exact hm.trans (place_add_le _ _ _)

end
end ZilberPink.Spectrum

/-!
## Local maps for a marked index

Two shared labels connect the new index to the two auxiliary
indices. The old index is used by an operator at its own
location. If several operators occupy the same location,
their local matrix entries multiply.
-/

namespace ZilberPink.Spectrum.Tensor
open private eval_left from ZilberPink.Spectrum.Restriction
noncomputable section
variable {ι τ : Type} {K : Type*} [Fintype ι] [DecidableEq ι] [Fintype τ] [DecidableEq τ] [Field K]

private theorem eval_link_left (e : Bool → τ) (N : ℕ) (A : Raw τ K)
    (l : ∀ j, ({i // e i = j} → Fin N) × A.site j → K) :
    ((Raw.merge e (Raw.diagonal N)).times A).eval l =
      ∑ s, A.eval (fun j y => l j (fun _ => s, y)) := by
  classical
  rw [eval_left, ← (Raw.mergeIndex e (Raw.diagonal N : Raw Bool K)).symm.sum_comp]
  change ∑ x : Bool → Fin N, (∑ s, if (fun _ => s) = x then (1 : K) else 0) *
    A.eval (fun j y => l j (fun i => x i, y)) = _
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  simp

open Classical in
private theorem sum_update (A : Raw ι K) (p : ι) (x : A.Index) (l : A.site p → K) :
    ∑ y : A.Index, (if ∀ i ≠ p, y i = x i then 1 else 0) * l (y p) * A.val y =
      ∑ b, l b * A.val (Function.update x p b) := by
  have he (y : A.Index) : (if ∀ i ≠ p, y i = x i then (1 : K) else 0) =
      ∑ b, if Function.update x p b = y then 1 else 0 := by
    rw [Fintype.sum_eq_single (y p)]
    · congr 1
      apply propext
      constructor
      · intro h
        funext i
        by_cases hi : i = p
        · subst i; simp
        simp [hi, h i hi]
      exact fun h i hi => by simpa [hi] using (congrFun h i).symm
    intro b hb
    exact if_neg fun h => hb (by simpa using congrFun h p)
  simp only [he, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp


private theorem swap_link (a b : τ) (R : ℕ) : (link a b R : Tensor τ K) ≤ link b a R := by
  let f := fun i : Bool => if i then b else a
  let g := fun i : Bool => if i then a else b
  let T : Raw Bool K := Raw.diagonal R
  have he (i : Bool) : f (!i) = g i := by cases i <;> rfl
  change (Raw.merge f T).Restr (Raw.merge g T)
  refine Raw.restr_of_val (fun j x i => x ⟨!i.val, (he i).trans i.2⟩) fun x => ?_
  obtain ⟨y, rfl⟩ := (Raw.mergeIndex f T).symm.surjective x
  change T.val y = T.val (fun i => y (!i))
  change Bool → Fin R at y
  simp [T, Raw.diagonal, funext_iff, and_comm]

theorem link_symm (a b : τ) (R : ℕ) : (link a b R : Tensor τ K) = link b a R :=
  le_antisymm (swap_link a b R) (swap_link b a R)

theorem link_self_le (a : τ) (R : ℕ) : (link a a R : Tensor τ K) ≤ 1 := by
  let f := fun _ : Bool => ()
  let g := fun _ : Unit => a
  let X : Raw Unit K := Raw.merge f (Raw.diagonal R)
  have h : ofRaw X ≤ 1 := by
    change X.Restr Raw.one
    refine ⟨fun _ x _ => X.val (fun _ => x), fun x => ?_⟩
    change X.val x = Raw.one.eval (fun i _ => X.val (fun _ => x i))
    rw [Raw.eval_one, Fintype.prod_unique]
  have he : (fun i : Bool => if i then a else a) = g ∘ f := by ext; simp [g]
  rw [link, he, ← place_comp, ← place_one g]
  exact place_mono g h

variable (T : Raw ι K) (p : ι) {R U V : ℕ}
  (C : T.site p → T.site p → Fin R → Fin R → K) (g : ι → τ) (a b : τ)

private theorem child_path (d : τ)
    (Q : (d = a → T.site p) → Fin R → Fin U → K)
    (L : (d = g p → T.site p) → T.site p → Fin U → Fin V → K)
    (D : (d = b → T.site p) → Fin V → Fin R → K)
    (h : ∀ x y α β, C x y α β = ∑ s, ∑ t,
      Q (fun _ => y) α s * L (fun _ => y) x s t * D (fun _ => y) t β) :
    place (Sum.elim g (fun i : Bool => if i then b else a)) (ofRaw (T.child p C)) ≤
      place (Function.update g p d) (ofRaw T) * link a (g p) U * link (g p) b V := by
  classical
  let f := Function.update g p d
  let e := Sum.elim g (fun i : Bool => if i then b else a)
  let k := fun i : Bool => if i then g p else a
  let l := fun i : Bool => if i then b else g p
  let A := T.child p C
  let B := Raw.merge f T
  let X := Raw.merge k (Raw.diagonal U : Raw Bool K)
  let Y := Raw.merge l (Raw.diagonal V : Raw Bool K)
  have hf : f p = d := Function.update_self ..
  have hf' (i : ι) (hi : i ≠ p) : f i = g i := Function.update_of_ne hi ..
  let keep (j : τ) (x : (Raw.merge e A).site j) (y : B.site j) :=
    ∀ i (hi : i ≠ p) (hj : g i = j), y ⟨i, (hf' i hi).trans hj⟩ = x ⟨.inl i, hj⟩
  let M (j : τ) (x : (Raw.merge e A).site j) (y : B.site j) (s : X.site j) (t : Y.site j) :=
    (if keep j x y then 1 else 0) *
    ((if ha : a = j then Q (fun hd => y ⟨p, hf.trans (hd.trans ha)⟩)
      (x ⟨.inr false, ha⟩) (s ⟨false, ha⟩) else 1) *
     (if hc : g p = j then L (fun hd => y ⟨p, hf.trans (hd.trans hc)⟩)
      (x ⟨.inl p, hc⟩) (s ⟨true, hc⟩) (t ⟨false, hc⟩) else 1) *
     (if hb : b = j then D (fun hd => y ⟨p, hf.trans (hd.trans hb)⟩)
      (t ⟨true, hb⟩) (x ⟨.inr true, hb⟩) else 1))
  rw [mul_assoc]
  change (Raw.merge e A).Restr (B.times (X.times Y))
  refine ⟨fun j x y => M j x y.1 y.2.1 y.2.2, fun z => ?_⟩
  obtain ⟨x, rfl⟩ := (Raw.mergeIndex e A).symm.surjective z
  let x' : T.Index := fun i => x (.inl i)
  let α := x (.inr false)
  let β := x (.inr true)
  have hy (y : T.Index) :
      (∀ j, keep j (fun i => x i) (fun i => y i)) ↔ ∀ i ≠ p, y i = x' i :=
    ⟨fun H i hi => H (g i) i hi rfl, fun H _ i hi _ => H i hi⟩
  have hm (y : T.Index) (s : Fin U) (t : Fin V) :
      ∏ j, M j (fun i => x i) (fun i => y i) (fun _ => s) (fun _ => t) =
        (if ∀ i ≠ p, y i = x' i then 1 else 0) *
          (Q (fun _ => y p) α s * L (fun _ => y p) (x' p) s t * D (fun _ => y p) t β) := by
    let P j := keep j (fun i => x i) (fun i => y i)
    change (∏ j, (if P j then 1 else 0) *
      ((if a = j then Q (fun _ => y p) α s else 1) *
       (if g p = j then L (fun _ => y p) (x' p) s t else 1) *
       (if b = j then D (fun _ => y p) t β else 1))) = _
    have hh : (∏ j, if P j then (1:K) else 0) = if ∀ i ≠ p, y i = x' i then 1 else 0 :=
      (Fintype.prod_boole (p := P)).trans (if_congr (hy y) rfl rfl)
    simp only [Finset.prod_mul_distrib, hh]
    simp
  change A.val x = (B.times (X.times Y)).eval
    (fun j y => M j (fun i => x i) y.1 y.2.1 y.2.2)
  rw [eval_left, ← (Raw.mergeIndex f T).symm.sum_comp]
  change A.val x = ∑ y : T.Index, T.val y *
    (X.times Y).eval (fun j z => M j (fun i => x i) (fun i => y i) z.1 z.2)
  simp only [X, Y, eval_link_left, Raw.eval_merge_diagonal, hm, ← Finset.mul_sum, ← h]
  change (∑ y, C (x' p) y α β * T.val (Function.update x' p y)) = _
  rw [← sum_update T p x' (fun y => C (x' p) y α β)]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem child_via (L : T.site p → Fin R → Fin U → K) (D : T.site p → Fin U → Fin R → K)
    (h : ∀ x y α β, C x y α β = ∑ t, L x α t * D y t β) :
    place (Sum.elim g (fun i : Bool => if i then b else a)) (ofRaw (T.child p C)) ≤
      place (Function.update g p b) (ofRaw T) * link a (g p) R * link (g p) b U := by
  refine child_path T p C g a b b (fun _ α s => if α = s then 1 else 0) (fun _ => L)
    (fun y => D (y rfl)) fun x y α β => ?_
  simp [h]

theorem child_via' (Q : T.site p → Fin R → Fin V → K) (J : T.site p → Fin V → Fin R → K)
    (h : ∀ x y α β, C x y α β = ∑ s, Q y α s * J x s β) :
    place (Sum.elim g (fun i : Bool => if i then b else a)) (ofRaw (T.child p C)) ≤
      place (Function.update g p a) (ofRaw T) * link a (g p) V * link (g p) b R := by
  refine child_path T p C g a b a (fun y => Q (y rfl)) (fun _ => J)
    (fun _ t β => if t = β then 1 else 0) fun x y α β => ?_
  simp [h]

theorem child_endpoint (h : g p = a ∨ g p = b) :
    place (Sum.elim g (fun i : Bool => if i then b else a)) (ofRaw (T.child p C)) ≤
      place g (ofRaw T) * link a b R := by
  have hc := child_path T p C g a b (g p)
    (fun _ α s => if α = s then 1 else 0) (fun y x => C x (y rfl))
    (fun _ t β => if t = β then 1 else 0) (by intros; simp)
  rw [Function.update_eq_self] at hc
  refine hc.trans ?_
  letI : Nonempty τ := ⟨a⟩
  rcases h with ha | hb
  · rw [ha]
    have hl := bounded.mul₂ (le_refl (place g (ofRaw T))) (link_self_le a R)
    simpa only [mul_one] using bounded.mul hl (link a b R)
  rw [hb]
  simpa only [mul_one] using
    bounded.mul₂ (le_refl (place g (ofRaw T) * link a b R)) (link_self_le b R)

end
end ZilberPink.Spectrum.Tensor
