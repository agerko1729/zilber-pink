import ZilberPink.MTDirectQuotient

/-!
# Ordered lists of variations of the same weight

Each sublist is obtained by selecting whole blocks, preserving
the order of the retained summands. One coordinate projection
works in every marking of the sum.
-/

namespace ZilberPink.Coordinates

open HodgeSum

variable {X : Type} [TopologicalSpace X] {n r s : ℕ}

structure WeightedVariation (M : ProjectiveModel X n) (w : ℤ) where
  r : ℕ
  V : Variation M r
  weight : V.weight = w

namespace WeightedVariation

variable {M : ProjectiveModel X n} {w : ℤ}

noncomputable def empty (M : ProjectiveModel X n) (w : ℤ) : WeightedVariation M w :=
  ⟨0, emptyVariation M w, rfl⟩

noncomputable def plus (U W : WeightedVariation M w) : WeightedVariation M w :=
  ⟨U.r + W.r, U.V.directSum W.V (U.weight.trans W.weight.symm), U.weight⟩

noncomputable def sum : List (WeightedVariation M w) → WeightedVariation M w
  | [] => empty M w
  | U :: L => plus U (sum L)

theorem rank_sum (L : List (WeightedVariation M w)) :
    (sum L).r = (L.map WeightedVariation.r).sum := by
  induction L with
  | nil => rfl
  | cons U L ih => exact congrArg (U.r + ·) ih

private def extendIndex (u : ℕ) (e : Fin s ↪ Fin r) : Fin (u + s) ↪ Fin (u + r) :=
  finSumFinEquiv.symm.toEmbedding.trans
    (((Function.Embedding.refl (Fin u)).sumMap e).trans finSumFinEquiv.toEmbedding)

private theorem extend_left (u : ℕ) (e : Fin s ↪ Fin r) (v : Vec (u + r)) :
    left (v ∘ extendIndex u e) = left v := by
  ext i
  simp [left, extendIndex, Function.Embedding.sumMap]

private theorem extend_right (u : ℕ) (e : Fin s ↪ Fin r) (v : Vec (u + r)) :
    right (v ∘ extendIndex u e) = right v ∘ e := by
  ext i
  simp [right, extendIndex, Function.Embedding.sumMap]

variable (U W : WeightedVariation M w) {i x : X}

private noncomputable def op (i x : X) (z : ℂ) : Mat U.r := torusOperator w U.V.label (U.V.H i x) z

private theorem op_plus (hx : x ∈ (plus U W).V.patch i) (z : ℂ) :
    (plus U W).op i x z = block (U.op i x z) (W.op i x z) :=
  torus_block w U.V.label W.V.label (U.V.polarized _ _ hx.1).basis (W.V.polarized _ _ hx.2).basis z

private def Projects : Prop :=
  ∃ e : Fin W.r ↪ Fin U.r, ∀ i x, x ∈ U.V.patch i → x ∈ W.V.patch i ∧
    ∀ (z : ℂ) (v : Vec U.r), (U.op i x z).mulVec v ∘ e = (W.op i x z).mulVec (v ∘ e)

private theorem projects_refl : U.Projects U :=
  ⟨Function.Embedding.refl _, fun _ _ h => ⟨h, fun _ _ => rfl⟩⟩

private theorem projects_right : (plus U W).Projects W := by
  refine ⟨Fin.natAddEmb U.r, fun i x hx => ⟨hx.2, fun z v => ?_⟩⟩
  rw [op_plus U W hx]
  exact right_mulVec _ _ _

variable {U W} {T : WeightedVariation M w}

private theorem projects_trans (h : U.Projects W) (k : W.Projects T) : U.Projects T := by
  obtain ⟨e, he⟩ := h
  obtain ⟨f, hf⟩ := k
  refine ⟨f.trans e, fun i x hx => ?_⟩
  obtain ⟨hw, he'⟩ := he i x hx
  obtain ⟨ht, hf'⟩ := hf i x hw
  exact ⟨ht, fun z v => (congrArg (· ∘ f) (he' z v)).trans (hf' z (v ∘ e))⟩

private theorem projects_cons (T : WeightedVariation M w) (h : U.Projects W) :
    (plus T U).Projects (plus T W) := by
  obtain ⟨e, he⟩ := h
  refine ⟨extendIndex T.r e, fun i x hx => ?_⟩
  obtain ⟨hw, he'⟩ := he i x hx.2
  have ht : x ∈ (plus T W).V.patch i := ⟨hx.1, hw⟩
  refine ⟨ht, fun z v => ?_⟩
  rw [op_plus T U hx, op_plus T W ht]
  change Vec (T.r + U.r) at v
  change (block (T.op i x z) (U.op i x z)).mulVec v ∘ extendIndex T.r e =
    (block (T.op i x z) (W.op i x z)).mulVec (v ∘ extendIndex T.r e)
  apply ext_vec (r := T.r) (s := W.r)
  · rw [extend_left, left_mulVec, left_mulVec, extend_left]
  · rw [extend_right, right_mulVec, right_mulVec, extend_right, he']

variable {K L : List (WeightedVariation M w)}

private theorem projects_sublist (h : K.Sublist L) : (sum L).Projects (sum K) := by
  induction h with
  | slnil => exact projects_refl _
  | cons U _ ih => exact projects_trans (projects_right U _) ih
  | cons_cons U _ ih => exact projects_cons U ih

/-- The matrix selecting the retained coordinates is fixed,
independently of the point and of the marking. -/
theorem projection_of_sublist (h : K.Sublist L) :
    ∃ e : Fin (sum K).r ↪ Fin (sum L).r, ∀ i x, x ∈ (sum L).V.patch i →
      (sum L).V.ChartQuotient (sum K).V i i (MTQuotient.byIndex e) x := by
  obtain ⟨e, he⟩ := projects_sublist h
  refine ⟨e, fun i x hx => ⟨hx, (he i x hx).1, fun z _ => ?_⟩⟩
  rw [(sum L).weight]
  apply Matrix.ext_iff_mulVec.mpr
  intro v
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, MTQuotient.byIndex_mulVec, MTQuotient.byIndex_mulVec]
  exact (he i x hx).2 z v

theorem quotient_of_sublist (h : K.Sublist L) : (sum L).V.LocalHodgeQuotient (sum K).V := by
  obtain ⟨e, he⟩ := projection_of_sublist h
  refine ⟨(sum L).weight.trans (sum K).weight.symm, fun x => ⟨x, x, MTQuotient.byIndex e, ?_⟩⟩
  exact ((sum L).V.openPatch x x ((sum L).V.covers x)).mono (he x)

end WeightedVariation
end ZilberPink.Coordinates
