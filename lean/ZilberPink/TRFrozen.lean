import ZilberPink.TRComposition
import ZilberPink.TSTensor
import ZilberPink.FFFrozen

/-!
# Local representations on joint variations

The source and target lists can have different weights.
Freezing both lists at the same points preserves the local
representation, including when a list is empty.
-/

namespace ZilberPink.Coordinates.WeightedVariation

variable {X : Type} [TopologicalSpace X] {n r : ℕ} {M : ProjectiveModel X n} {w w' : ℤ}
    {V : Variation M r} {U W : WeightedVariation M w} {U' W' : WeightedVariation M w'}

theorem representation_empty (V : Variation M r) (w : ℤ) :
    V.LocalHodgeRepresentation (empty M w).V := by
  intro x
  refine ⟨x, x, (TensorExpr.trivial 0).action, (V.openPatch x x (V.covers x)).mono ?_⟩
  intro y hy
  exact ⟨hy, Set.mem_univ y, (TensorExpr.trivial 0).regularHom (V.markedGroup_rational hy),
    fun _ _ => Subsingleton.elim (α := Mat 0) _ _⟩

theorem representation_pair (h : V.LocalHodgeRepresentation U.V) (k : V.LocalHodgeRepresentation W.V) :
    V.LocalHodgeRepresentation (U.plus W).V := by
  intro x
  obtain ⟨φ, hp⟩ := h.preferred x
  obtain ⟨ψ, hq⟩ := k.preferred x
  refine ⟨x, x, fun A => HodgeSum.block (φ A) (ψ A), (hp.and hq).mono ?_⟩
  rintro y ⟨⟨hy, hu, hf, he⟩, ⟨_, hw, hg, he'⟩⟩
  refine ⟨hy, ⟨hu, hw⟩, hf.sumMatrix hg, fun z hz => ?_⟩
  change HodgeSum.block (φ _) (ψ _) = torusOperator U.V.weight (Fin.append U.V.label W.V.label)
    (HodgeSum.block (U.V.H x y) (W.V.H x y)) z
  rw [he z hz, he' z hz, HodgeSum.torus_block _ _ _ (U.V.polarized _ _ hu).basis (W.V.polarized _ _ hw).basis,
    W.weight.trans U.weight.symm]

theorem representation_plus (h : U.V.LocalHodgeRepresentation U'.V) (k : W.V.LocalHodgeRepresentation W'.V) :
    (U.plus W).V.LocalHodgeRepresentation (U'.plus W').V :=
  representation_pair ((U.V.directSum_quotient_left W.V (U.weight.trans W.weight.symm)).representation.trans h)
    ((U.V.directSum_quotient_right W.V (U.weight.trans W.weight.symm)).representation.trans k)

theorem representation_sum (L : List (WeightedVariation M w)) (h : ∀ U ∈ L, V.LocalHodgeRepresentation U.V) :
    V.LocalHodgeRepresentation (sum L).V := by
  induction L with
  | nil => exact representation_empty _ _
  | cons U L ih =>
    exact representation_pair (h U (List.mem_cons_self ..)) (ih fun W hW => h W (List.mem_cons_of_mem _ hW))

theorem representation_freeze (h : U.V.LocalHodgeRepresentation U'.V) (x : X) :
    (U.freeze x).V.LocalHodgeRepresentation (U'.freeze x).V :=
  h.pullback (M.regular_const M x)

theorem representation_frozenList (h : U.V.LocalHodgeRepresentation U'.V) (L : List X) :
    (U.frozenList L).V.LocalHodgeRepresentation (U'.frozenList L).V := by
  induction L with
  | nil => exact representation_empty _ _
  | cons x L ih => exact representation_plus (representation_freeze h x) ih

theorem representation_withFrozen (h : U.V.LocalHodgeRepresentation U'.V) (L : List X) :
    (U.withFrozen L).V.LocalHodgeRepresentation (U'.withFrozen L).V :=
  representation_plus h (representation_frozenList h L)

end ZilberPink.Coordinates.WeightedVariation
