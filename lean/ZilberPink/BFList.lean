import ZilberPink.MTListSingle

/-!
# Concatenating ordered sums of variations

After identifying the two ranks by associativity of addition,
the block sums agree in every marking, including their changes
of integral basis and their polarizations.
-/

namespace ZilberPink.Coordinates

variable {r s t : ℕ}

private theorem cast_left (i : Fin r) (s t : ℕ) :
    Fin.cast (Nat.add_assoc r s t) ((i.castAdd s).castAdd t) = i.castAdd (s + t) := rfl

private theorem cast_middle (r : ℕ) (i : Fin s) (t : ℕ) :
    Fin.cast (Nat.add_assoc r s t) ((i.natAdd r).castAdd t) = (i.castAdd t).natAdd r := rfl

private theorem cast_right (r s : ℕ) (i : Fin t) :
    Fin.cast (Nat.add_assoc r s t) (i.natAdd (r + s)) = (i.natAdd s).natAdd r := by
  apply Fin.ext
  exact Nat.add_assoc _ _ _

namespace HodgeSum

variable {R : Type*} [CommRing R]

theorem block_assoc (A : Matrix (Fin r) (Fin r) R) (B : Matrix (Fin s) (Fin s) R)
    (C : Matrix (Fin t) (Fin t) R) (i j : Fin (r + s + t)) :
    block (block A B) C i j =
      block A (block B C) (Fin.cast (Nat.add_assoc r s t) i) (Fin.cast (Nat.add_assoc r s t) j) := by
  refine Fin.addCases (Fin.addCases ?_ ?_) ?_ i <;> intro i' <;>
    refine Fin.addCases (Fin.addCases ?_ ?_) ?_ j <;> intro j' <;>
    simp only [cast_left, cast_middle, cast_right, block_ll, block_lr, block_rl, block_rr]

private theorem empty_block (A : Matrix (Fin 0) (Fin 0) R) (B : Matrix (Fin r) (Fin r) R)
    (i j : Fin (0 + r)) :
    block A B i j = B (Fin.cast (Nat.zero_add r) i) (Fin.cast (Nat.zero_add r) j) := by
  have h (k : Fin (0 + r)) : Fin.natAdd 0 (Fin.cast (Nat.zero_add r) k) = k := Fin.ext (Nat.zero_add _)
  simpa only [h] using block_rr A B (Fin.cast (Nat.zero_add r) i) (Fin.cast (Nat.zero_add r) j)

end HodgeSum

namespace WeightedVariation

variable {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n} {w : ℤ}

private theorem ext_rank {U W : WeightedVariation M w} (h : U.r = W.r)
    (hl : ∀ a, U.V.label a = W.V.label (Fin.cast h a))
    (hp : ∀ i, U.V.patch i = W.V.patch i)
    (hc : ∀ i j x a b, U.V.change i j x a b = W.V.change i j x (Fin.cast h a) (Fin.cast h b))
    (hq : ∀ i a b, U.V.Q i a b = W.V.Q i (Fin.cast h a) (Fin.cast h b))
    (hb : ∀ i x a b, U.V.H i x a b = W.V.H i x (Fin.cast h a) (Fin.cast h b)) :
    U = W := by
  obtain ⟨r, V, hv⟩ := U
  obtain ⟨s, W, hw⟩ := W
  change r = s at h
  subst s
  have he : V = W := by
    cases V
    cases W
    congr 1
    · exact hv.trans hw.symm
    · exact funext hl
    · exact funext hp
    · exact funext fun i => funext fun j => funext fun x => funext fun a => funext (hc i j x a)
    · exact funext fun i => funext fun a => funext (hq i a)
    · exact funext fun i => funext fun x => funext fun a => funext (hb i x a)
  subst W
  rfl

theorem plus_assoc (U V W : WeightedVariation M w) :
    plus (plus U V) W = plus U (plus V W) := by
  apply ext_rank (Nat.add_assoc U.r V.r W.r)
  · change ∀ i : Fin (U.r + V.r + W.r), Fin.append (Fin.append U.V.label V.V.label) W.V.label i =
      Fin.append U.V.label (Fin.append V.V.label W.V.label) (Fin.cast (Nat.add_assoc U.r V.r W.r) i)
    intro i
    refine Fin.addCases (Fin.addCases ?_ ?_) ?_ i <;> intro j <;>
      simp only [cast_left, cast_middle, cast_right, Fin.append_left, Fin.append_right]
  · exact fun i => Set.inter_assoc _ _ _
  · exact fun i j x => HodgeSum.block_assoc _ _ _
  · exact fun i => HodgeSum.block_assoc _ _ _
  · exact fun i x => HodgeSum.block_assoc _ _ _

@[simp] theorem empty_plus (U : WeightedVariation M w) : plus (empty M w) U = U := by
  apply ext_rank (Nat.zero_add U.r)
  · change ∀ i : Fin (0 + U.r), Fin.append (0 : Fin 0 → ℤ) U.V.label i =
      U.V.label (Fin.cast (Nat.zero_add U.r) i)
    intro i
    have h : Fin.natAdd 0 (Fin.cast (Nat.zero_add U.r) i) = i := Fin.ext (Nat.zero_add _)
    simpa only [h] using Fin.append_right (0 : Fin 0 → ℤ) U.V.label (Fin.cast (Nat.zero_add U.r) i)
  · exact fun i => Set.univ_inter _
  · exact fun i j x => HodgeSum.empty_block _ _
  · exact fun i => HodgeSum.empty_block _ _
  · exact fun i x => HodgeSum.empty_block _ _

theorem sum_append (K L : List (WeightedVariation M w)) : sum (K ++ L) = plus (sum K) (sum L) := by
  induction K with
  | nil => exact (empty_plus _).symm
  | cons U K ih => rw [List.cons_append, sum, sum, ih, plus_assoc]

theorem sum_flatten (L : List (List (WeightedVariation M w))) : sum L.flatten = sum (L.map sum) := by
  induction L with
  | nil => rfl
  | cons K L ih => rw [List.flatten_cons, sum_append, ih, List.map_cons, sum]

end WeightedVariation
end ZilberPink.Coordinates
