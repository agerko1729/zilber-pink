import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic.Ring

/-!
# A weighted exterior identity

In the ordered subset basis, adjoining or deleting a label has
sign determined by the preceding labels. The two possible orders
of these operations cancel off the diagonal. To control the two
intermediate dimensions simultaneously, choose a degree maximizing
the dimension divided by the corresponding power of the weight.
-/

namespace ZilberPink.Spectrum
noncomputable section
variable {X : Type} [Fintype X] [DecidableEq X] {K : Type*} [Field K]

private abbrev Level (X : Type) (n : ℤ) := {s : Finset X // (s.card : ℤ) = n}

private def swapSign (x y : X) : K := if Fintype.equivFin X y < Fintype.equivFin X x then -1 else 1

private def sign (x : X) (s : Finset X) : K := ∏ y ∈ s, swapSign x y

omit [DecidableEq X] in
private theorem sign_square (x : X) (s : Finset X) : sign x s * sign x s = (1 : K) := by
  unfold sign
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun y _ => ?_
  unfold swapSign
  split <;> simp

private theorem cancel_sign {x y : X} (h : x ≠ y) {a b : Finset X}
    (hy : y ∈ a) (hx : x ∈ b) (he : a.erase y = b.erase x) :
    sign x a * sign y b + sign y a * sign x b = (0 : K) := by
  have ha (z : X) : (sign z a : K) = swapSign z y * sign z (a.erase y) :=
    (Finset.mul_prod_erase _ _ hy).symm
  have hb (z : X) : (sign z b : K) = swapSign z x * sign z (b.erase x) :=
    (Finset.mul_prod_erase _ _ hx).symm
  rw [ha, hb, ha, hb, he]
  rcases lt_or_gt_of_ne ((Fintype.equivFin X).injective.ne h) with hl | hl <;>
    simp [swapSign, hl, hl.not_gt, mul_comm]

omit [Fintype X] in
private theorem overlap_iff {x y : X} (h : x ≠ y) (a b : Finset X) :
    (x ∉ a ∧ y ∉ b ∧ insert x a = insert y b) ↔ (y ∈ a ∧ x ∈ b ∧ a.erase y = b.erase x) := by
  simp only [Finset.ext_iff, Finset.mem_insert, Finset.mem_erase]
  grind

private theorem overlap_sum (A B : Prop) [Decidable A] [Decidable B]
    (u v : Finset X) (a b : K) (n : ℤ) (hu : A → (u.card : ℤ) = n) :
    ∑ t : Level X n, (if A ∧ u = t.val then a else 0) * (if B ∧ v = t.val then b else 0) =
      if A ∧ B ∧ u = v then a * b else 0 := by
  by_cases h : A
  · rw [Fintype.sum_eq_single (⟨u, hu h⟩ : Level X n)]
    · simp [h, eq_comm]
    intro y hy
    have he : u ≠ y.val := fun hh => hy (Subtype.ext hh.symm)
    simp [he]
  simp [h]

private def up (x : X) (a t : Finset X) : K := if x ∉ a ∧ insert x a = t then sign x a else 0

private def down (x : X) (a t : Finset X) : K := if x ∈ a ∧ a.erase x = t then sign x a else 0

private theorem level_identity (n : ℤ) (x y : X) (a b : Level X n) :
    (∑ t : Level X (n+1), (up x a.val t.val : K) * up y b.val t.val) +
      (∑ t : Level X (n-1), down y a.val t.val * down x b.val t.val) =
        if x = y ∧ a = b then 1 else 0 := by
  have hi (hx : x ∉ a.val) : ((insert x a.val).card : ℤ) = n + 1 := by
    rw [Finset.card_insert_of_notMem hx, Nat.cast_add, Nat.cast_one, a.property]
  have hd (hy : y ∈ a.val) : ((a.val.erase y).card : ℤ) = n - 1 := by
    have := Finset.card_erase_add_one hy
    have := a.property
    omega
  unfold up down
  rw [overlap_sum _ _ _ _ _ _ _ hi, overlap_sum _ _ _ _ _ _ _ hd]
  by_cases he : x = y
  · subst y
    by_cases hab : a = b
    · subst b
      by_cases hx : x ∈ a.val <;> simp [hx, sign_square]
    have hi' : ¬ (x ∉ a.val ∧ x ∉ b.val ∧ insert x a.val = insert x b.val) := by
      rintro ⟨h₁, h₂, h₃⟩
      apply hab
      apply Subtype.ext
      rw [← Finset.erase_insert h₁, ← Finset.erase_insert h₂, h₃]
    have hd' : ¬ (x ∈ a.val ∧ x ∈ b.val ∧ a.val.erase x = b.val.erase x) := by
      rintro ⟨h₁, h₂, h₃⟩
      apply hab
      apply Subtype.ext
      rw [← Finset.insert_erase h₁, ← Finset.insert_erase h₂, h₃]
    simp only [if_neg hi', if_neg hd', hab, and_false, if_false, add_zero]
  simp only [he, false_and, if_false, overlap_iff he]
  by_cases hh : y ∈ a.val ∧ x ∈ b.val ∧ a.val.erase y = b.val.erase x
  · rw [if_pos hh, if_pos hh]
    exact cancel_sign he hh.1 hh.2.1 hh.2.2
  rw [if_neg hh, if_neg hh, add_zero]

private theorem weighted_level (X : Type) [Fintype X] [DecidableEq X] (r : ℝ) (hr : 0 < r) :
    ∃ n : ℤ, 0 < Fintype.card (Level X n) ∧
      ∀ d : ℤ, (Fintype.card (Level X (n+d)) : ℝ) ≤ r ^ d * Fintype.card (Level X n) := by
  let s := Finset.univ.image (fun a : Finset X => (a.card : ℤ))
  let w := fun m => (Fintype.card (Level X m) : ℝ) / r ^ m
  obtain ⟨n, hn, hmax⟩ := Finset.exists_max_image s w (Finset.univ_nonempty.image _)
  obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hn
  refine ⟨n, Fintype.card_pos_iff.mpr ⟨⟨a, ha⟩⟩, fun d => ?_⟩
  rcases isEmpty_or_nonempty (Level X (n+d)) with h | ⟨⟨b, hb⟩⟩
  · rw [Fintype.card_eq_zero_iff.mpr h, Nat.cast_zero]
    exact mul_nonneg (zpow_pos hr _).le (Nat.cast_nonneg _)
  have h := hmax (n+d) (Finset.mem_image.mpr ⟨b, Finset.mem_univ _, hb⟩)
  unfold w at h
  rw [div_le_div_iff₀ (zpow_pos hr _) (zpow_pos hr _), zpow_add₀ hr.ne'] at h
  apply (mul_le_mul_iff_left₀ (zpow_pos hr n)).mp
  simpa only [mul_comm, mul_left_comm, mul_assoc] using h

/-- The two orders of exterior multiplication and contraction recover
the identity, with the intermediate sizes bounded by reciprocal weights.
Either intermediate space can have dimension zero. -/
theorem exterior_identity (X : Type) [Fintype X] [DecidableEq X] (K : Type*) [Field K]
    (r : ℝ) (hr : 0 < r) :
    ∃ R U V : ℕ, 0 < R ∧ (U : ℝ) ≤ r * R ∧ (V : ℝ) ≤ r⁻¹ * R ∧
      ∃ (P : X → Fin R → Fin U → K) (D : X → Fin U → Fin R → K)
        (Q : X → Fin R → Fin V → K) (J : X → Fin V → Fin R → K),
        ∀ x y a b, (∑ t, P x a t * D y t b) + (∑ t, Q y a t * J x t b) =
          if x = y ∧ a = b then 1 else 0 := by
  obtain ⟨n, hn, hd⟩ := weighted_level X r hr
  let e := fun m => (Fintype.equivFin (Level X m)).symm
  refine ⟨Fintype.card (Level X n), Fintype.card (Level X (n+1)), Fintype.card (Level X (n-1)),
    hn, by simpa using hd 1, by simpa [sub_eq_add_neg] using hd (-1), ?_⟩
  let P := fun x a t => up (K := K) x (e n a).val (e (n+1) t).val
  let Q := fun x a t => down (K := K) x (e n a).val (e (n-1) t).val
  refine ⟨P, fun y t b => P y b t, Q, fun x t b => Q x b t, fun x y a b => ?_⟩
  have h := level_identity (K := K) n x y (e n a) (e n b)
  rw [← (e (n+1)).sum_comp, ← (e (n-1)).sum_comp] at h
  simpa only [(e n).injective.eq_iff] using h

end
end ZilberPink.Spectrum
