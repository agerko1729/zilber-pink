import ZilberPink.Spectrum.Composition
import ZilberPink.Spectrum.Tags

/-! # Joining blocks with a common label -/

namespace ZilberPink.Spectrum.Blocks
noncomputable section
variable {n : ℕ} {J : Type} [Fintype J] [DecidableEq J]

private theorem from_labels (f : Fin n → J) (hf : Function.Surjective f) :
    ∃ (R : Blocks n) (e : Fin R.q ≃ J),
      (∀ x, e (R.pos.symm x).1 = f x) ∧ ∀ j, R.length j = Fintype.card {x // f x = e j} := by
  let e := (Fintype.equivFin J).symm
  let C := fun j => {x // f x = e j}
  let p : (Σ j, Fin (Fintype.card (C j))) ≃ Fin n :=
    (Equiv.sigmaCongr e (fun j => (Fintype.equivFin (C j)).symm)).trans (Equiv.sigmaFiberEquiv f)
  have hn (j) : 0 < Fintype.card (C j) := Fintype.card_pos_iff.mpr (by
    obtain ⟨x, hx⟩ := hf (e j)
    exact ⟨⟨x, hx⟩⟩)
  refine ⟨⟨_, _, p, hn⟩, e, fun x => ?_, fun _ => rfl⟩
  obtain ⟨⟨j, t⟩, rfl⟩ := p.surjective x
  change e (p.symm (p ⟨j, t⟩)).1 = _
  rw [p.symm_apply_apply]
  exact ((Fintype.equivFin (C j)).symm t).property.symm

theorem group (P : Blocks n) (f : Fin P.q → J) (hf : Function.Surjective f)
    {a b : ℕ} (ha : ∀ j, P.length j ≤ a) (hb : ∀ j, Fintype.card {k // f k = j} ≤ b) :
    ∃ (R : Blocks n) (e : Fin R.q ≃ J),
      (∀ x, e (R.pos.symm x).1 = f (P.pos.symm x).1) ∧ ∀ j, R.length j ≤ a * b := by
  let g := fun x => f (P.pos.symm x).1
  have hg : Function.Surjective g := by
    rintro j
    obtain ⟨i, rfl⟩ := hf j
    exact ⟨P.pos ⟨i, ⟨0, P.nonempty i⟩⟩, by simp [g]⟩
  obtain ⟨R, e, he, hl⟩ := from_labels g hg
  refine ⟨R, e, he, fun j => ?_⟩
  let v (x : {x // g x = e j}) : Σ k : {k // f k = e j}, Fin (P.length k) :=
    ⟨⟨(P.pos.symm x.val).1, x.property⟩, (P.pos.symm x.val).2⟩
  have hv : Function.Injective v := by
    intro x y h
    let w : (Σ k : {k // f k = e j}, Fin (P.length k)) → (Σ k, Fin (P.length k)) :=
      fun k => ⟨k.1.val, k.2⟩
    exact Subtype.ext (P.pos.symm.injective (congrArg w h))
  rw [hl]
  refine (Fintype.card_le_of_injective v hv).trans ?_
  simp only [Fintype.card_sigma, Fintype.card_fin]
  refine (Finset.sum_le_sum fun k _ => ha k.val).trans ?_
  simpa [mul_comm] using Nat.mul_le_mul_left a (hb (e j))

/-- Entries on compatible words multiply across blocks when independent
local witnesses can be joined and their values are locally determined. -/
theorem local_factors {X Y W : Type} {K : Type*} [CommMonoidWithZero K] (P : Blocks n)
    (f : W → Fin n → X) (g : W → Fin n → Y) (L : (Fin n → X) → (Fin n → Y) → K)
    (v : Fin P.q → W → K) (F : Finset K) (h₀ : 0 ∈ F) (hv : ∀ j w, v j w ∈ F)
    (hon : ∀ w, L (f w) (g w) = ∏ j, v j w)
    (hoff : ∀ x y, (¬ ∃ w, x = f w ∧ y = g w) → L x y = 0)
    (hu : ∀ j w u, P.words X (f w) j = P.words X (f u) j →
      P.words Y (g w) j = P.words Y (g u) j → v j w = v j u)
    (hs : ∀ t : Fin P.q → W, ∃ w, ∀ j, P.words X (f w) j = P.words X (f (t j)) j ∧
      P.words Y (g w) j = P.words Y (g (t j)) j) :
    ∃ m : ∀ j, (Fin (P.length j) → X) → (Fin (P.length j) → Y) → K,
      (∀ j x y, m j x y ∈ F) ∧ ∀ x y, L x y = ∏ j, m j (P.words X x j) (P.words Y y j) := by
  classical
  let m := fun j x y => if h : ∃ w, x = P.words X (f w) j ∧ y = P.words Y (g w) j then v j h.choose else 0
  refine ⟨m, fun j x y => ?_, fun x y => ?_⟩
  · unfold m
    split
    · exact hv _ _
    exact h₀
  by_cases h : ∀ j, ∃ w, P.words X x j = P.words X (f w) j ∧ P.words Y y j = P.words Y (g w) j
  · obtain ⟨w, hw⟩ := hs (fun j => (h j).choose)
    have he : x = f w := (P.words X).injective (funext fun j => (h j).choose_spec.1.trans (hw j).1.symm)
    have he' : y = g w := (P.words Y).injective (funext fun j => (h j).choose_spec.2.trans (hw j).2.symm)
    refine ((congrArg₂ L he he').trans (hon w)).trans (Finset.prod_congr rfl fun j _ => ?_)
    simp only [m, dif_pos (h j)]
    exact hu _ _ _ (hw j).1 (hw j).2
  obtain ⟨j, hj⟩ := not_forall.mp h
  rw [hoff x y (by rintro ⟨w, rfl, rfl⟩; exact hj ⟨w, rfl, rfl⟩)]
  exact (Finset.prod_eq_zero (Finset.mem_univ j) (show m _ _ _ = 0 from dif_neg hj)).symm

end
end ZilberPink.Spectrum.Blocks

/-!
## Enlarging the blocks of a left subword

Every original block containing a left label goes to its unique
left block. An entirely right block stays separate.
-/

namespace ZilberPink.Spectrum.Pattern
noncomputable section
variable {n : ℕ} {P : Blocks n} (p : Pattern P) (Q : Blocks p.left)

abbrev Group := Fin Q.q ⊕ {j // (p j).val = 0}

def group (j : Fin P.q) : p.Group Q :=
  if h : (p j).val = 0 then .inr ⟨j, h⟩
  else .inl (Q.pos.symm (p.leftPos ⟨j, ⟨0, Nat.pos_of_ne_zero h⟩⟩)).1

theorem group_left (h : Q.coarsens p.seeds) (a : Fin p.left) :
    p.group Q (p.leftPos.symm a).1 = .inl (Q.pos.symm a).1 := by
  obtain ⟨⟨j, t⟩, rfl⟩ := p.leftPos.surjective a
  have hp : (p j).val ≠ 0 := (Nat.zero_le _).trans_lt t.isLt |>.ne'
  rw [p.leftPos.symm_apply_apply, group, dif_neg hp]
  congr 1
  exact h _ (List.mem_ofFn.mpr ⟨j, rfl⟩) _ (List.mem_ofFn.mpr ⟨_, rfl⟩) _ (List.mem_ofFn.mpr ⟨t, rfl⟩)

theorem group_surjective (h : Q.coarsens p.seeds) : Function.Surjective (p.group Q) := by
  rintro (j | j)
  · refine ⟨(p.leftPos.symm (Q.pos ⟨j, ⟨0, Q.nonempty j⟩⟩)).1, ?_⟩
    rw [p.group_left Q h, Q.pos.symm_apply_apply]
  exact ⟨j.val, by simp [group, j.property]⟩

theorem group_card {D : ℕ} (hd : ∀ j, Q.length j ≤ D) (z : p.Group Q) :
    Fintype.card {j // p.group Q j = z} ≤ D + 1 := by
  cases z with
  | inl k =>
    have hh (j : {j // p.group Q j = .inl k}) :
        ∃ t : Fin (Q.length k), (p.leftPos.symm (Q.pos ⟨k, t⟩)).1 = j.val := by
      have he := j.property
      unfold group at he
      split at he
      · contradiction
      rename_i hn
      let x := p.leftPos ⟨j.val, ⟨0, Nat.pos_of_ne_zero hn⟩⟩
      obtain ⟨⟨u, t⟩, ht⟩ := Q.pos.surjective x
      have hu : (Q.pos.symm x).1 = k := Sum.inl.inj he
      rw [← ht, Q.pos.symm_apply_apply] at hu
      change u = k at hu
      subst u
      exact ⟨t, by rw [ht]; simp [x]⟩
    choose f hf using hh
    have hi : Function.Injective f := fun a b hab => Subtype.ext (by rw [← hf a, ← hf b, hab])
    have ht := Fintype.card_le_of_injective f hi
    rw [Fintype.card_fin] at ht
    exact (ht.trans (hd k)).trans (Nat.le_succ D)
  | inr k =>
    have he (j : {j // p.group Q j = .inr k}) : j.val = k.val := by
      have hh := j.property
      unfold group at hh
      split at hh
      · exact congrArg Subtype.val (Sum.inr.inj hh)
      contradiction
    have hi : Function.Injective (fun _ : {j // p.group Q j = .inr k} => (0 : Fin (D+1))) :=
      fun a b _ => Subtype.ext ((he a).trans (he b).symm)
    simpa using Fintype.card_le_of_injective _ hi

end
end ZilberPink.Spectrum.Pattern

/-! ## Reading and joining words on groups of blocks -/

namespace ZilberPink.Spectrum.Pattern
noncomputable section
variable {n : ℕ} {P R : Blocks n} (p : Pattern P) {X Z : Type}

private theorem words_eq {x y : Fin n → X} {j : Fin R.q} :
    R.words X x j = R.words X y j ↔ ∀ t, (R.pos.symm t).1 = j → x t = y t := by
  constructor
  · intro h t ht
    obtain ⟨⟨k, a⟩, rfl⟩ := R.pos.surjective t
    rw [R.pos.symm_apply_apply] at ht
    change k = j at ht
    subst k
    exact congrFun h a
  exact fun h => funext fun k => h _ (by rw [R.pos.symm_apply_apply])

private theorem zip_block (t : p.Tags) (a : Fin p.left → X) (z : Fin p.right → Z) (j : Fin P.q) :
    P.words _ (zipWord (p.layout t) a z) j = zipWord (p.block j (t j))
      (fun b => a (p.leftPos ⟨j, b⟩)) (fun c => z (p.rightPos ⟨j, c⟩)) := by
  funext i
  change zipWord (p.layout t) a z (P.pos ⟨j, i⟩) = _
  obtain ⟨b | c, rfl⟩ := (p.block j (t j)).surjective i
  · rw [← p.layout_left, zipWord_inl, zipWord_inl]
  rw [← p.layout_right, zipWord_inr, zipWord_inr]

variable (g : Fin P.q → Fin R.q) (hg : ∀ x, (R.pos.symm x).1 = g (P.pos.symm x).1)
include hg

theorem read_left {t u : p.Tags} {a b : Fin p.left → X} {z w : Fin p.right → Z} {j : Fin R.q}
    (h : R.words _ (zipWord (p.layout t) a z) j = R.words _ (zipWord (p.layout u) b w) j)
    (i : Fin p.left) (hi : g (p.leftPos.symm i).1 = j) : a i = b i := by
  obtain ⟨⟨k, c⟩, rfl⟩ := p.leftPos.surjective i
  rw [p.leftPos.symm_apply_apply] at hi
  have he : P.words _ (zipWord (p.layout t) a z) k = P.words _ (zipWord (p.layout u) b w) k :=
    words_eq.mpr (fun x hx => words_eq.mp h x (by rw [hg, hx]; exact hi))
  rw [zip_block, zip_block] at he
  exact congrFun (zipWord_unique (p.block_injective k) he).2.1 c

theorem join_words (t : Fin R.q → p.Tags) (a : Fin R.q → Fin p.left → X)
    (z : Fin R.q → Fin p.right → Z) (j : Fin R.q) :
    R.words _ (zipWord (p.layout (fun k => t (g k) k))
      (fun i => a (g (p.leftPos.symm i).1) i) (fun i => z (g (p.rightPos.symm i).1) i)) j =
      R.words _ (zipWord (p.layout (t j)) (a j) (z j)) j := by
  refine words_eq.mpr fun x hx => ?_
  obtain ⟨⟨k, c⟩, rfl⟩ := P.pos.surjective x
  rw [hg, P.pos.symm_apply_apply] at hx
  change g k = j at hx
  have hh : P.words _ (zipWord (p.layout (fun k => t (g k) k))
      (fun i => a (g (p.leftPos.symm i).1) i) (fun i => z (g (p.rightPos.symm i).1) i)) k =
      P.words _ (zipWord (p.layout (t j)) (a j) (z j)) k := by
    simp only [zip_block, Equiv.symm_apply_apply, hx]
  exact congrFun hh c

end
end ZilberPink.Spectrum.Pattern

/-!
## Local matrices on the two summands

Enlarge the blocks carrying a left matrix. Their right subwords
and the remaining right-only blocks are copied identically.
-/

namespace ZilberPink.Spectrum.Raw
open scoped NumberField
noncomputable section
variable {ι : Type} {K : Type*} [Field K] [Fintype ι] [DecidableEq ι]
variable {A B : Raw ι K} {n d D : ℕ} {F : Finset (𝓞 K)} {s : List (List (Fin n))}

open Classical in
theorem factors_lift (P : Blocks n) (hs : P.coarsens s) (hd : ∀ j, P.length j ≤ d)
    (p : Pattern P) (Z : Raw ι K) {L : Maps A B p.left} (h : Factors p.seeds D F L) :
    Factors s (d * (D + 1)) (insert 0 (insert 1 F)) (liftMaps p.layout Z L) := by
  obtain ⟨Q, hQ, hD, M, hM, rfl⟩ := h
  obtain ⟨R, e, he, hr⟩ := P.group (p.group Q) (p.group_surjective Q hQ) hd (p.group_card Q hD)
  let g := fun j => e.symm (p.group Q j)
  have hg (x) : (R.pos.symm x).1 = g (P.pos.symm x).1 := e.eq_symm_apply.mpr (he x)
  have hR : R.coarsens s := fun t ht x hx y hy => by rw [hg, hg, hs t ht x hx y hy]
  let G := insert 0 (insert 1 F)
  have H (i : ι) :
      ∃ m : ∀ j, (Fin (R.length j) → A.site i ⊕ Z.site i) → (Fin (R.length j) → B.site i ⊕ Z.site i) → 𝓞 K,
        (∀ j x y, m j x y ∈ G) ∧ ∀ x y, liftWord p.layout (assemble Q M i) x y =
          ∏ j, m j (R.words _ x j) (R.words _ y j) := by
    let W := p.Tags × (Fin p.left → A.site i) × (Fin p.left → B.site i) × (Fin p.right → Z.site i)
    let u := fun w : W => zipWord (p.layout w.1) w.2.1 w.2.2.2
    let v := fun w : W => zipWord (p.layout w.1) w.2.2.1 w.2.2.2
    let f (w : W) : p.Group Q → 𝓞 K := Sum.elim
      (fun k => M k i (Q.words _ w.2.1 k) (Q.words _ w.2.2.1 k)) (fun _ => 1)
    refine R.local_factors u v _ (fun j w => f w (e j)) G (Finset.mem_insert_self ..) ?_ ?_ ?_ ?_ ?_
    · intro j w
      change f w (e j) ∈ G
      cases e j with
      | inl k => exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hM _ _ _ _))
      | inr k => exact Finset.mem_insert_of_mem (Finset.mem_insert_self ..)
    · intro w
      unfold u v
      rw [liftWord_zip p.injective, e.prod_comp, Fintype.prod_sum_type]
      simp only [f, Sum.elim_inl, Sum.elim_inr, Finset.prod_const_one, mul_one]
      rfl
    · intro x y hxy
      apply liftWord_off
      rintro ⟨t, a, b, c, hx, hy⟩
      exact hxy ⟨⟨t, a, b, c⟩, hx, hy⟩
    · intro j w w' hu hv
      change f w (e j) = f w' (e j)
      cases hj : e j with
      | inr k => rfl
      | inl k =>
        have ht (a : Fin (Q.length k)) : g (p.leftPos.symm (Q.pos ⟨k, a⟩)).1 = j := by
          unfold g
          rw [p.group_left Q hQ, Q.pos.symm_apply_apply, ← hj, e.symm_apply_apply]
        exact congrArg₂ (M k i)
          (funext fun a => p.read_left g hg hu _ (ht a))
          (funext fun a => p.read_left g hg hv _ (ht a))
    intro t
    refine ⟨⟨fun k => (t (g k)).1 k, fun a => (t (g (p.leftPos.symm a).1)).2.1 a,
      fun a => (t (g (p.leftPos.symm a).1)).2.2.1 a, fun b => (t (g (p.rightPos.symm b).1)).2.2.2 b⟩,
      fun j => ?_⟩
    exact ⟨p.join_words g hg (fun k => (t k).1) (fun k => (t k).2.1) (fun k => (t k).2.2.2) j,
      p.join_words g hg (fun k => (t k).1) (fun k => (t k).2.2.1) (fun k => (t k).2.2.2) j⟩
  choose m hm ht using H
  exact ⟨R, hR, hr, fun j i => m i j, fun j i => hm i j,
    funext fun i => funext fun x => funext fun y => ht i x y⟩

end
end ZilberPink.Spectrum.Raw
