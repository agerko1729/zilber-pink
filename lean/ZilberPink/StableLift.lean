import ZilberPink.SpreadRetraction
import ZilberPink.SpreadInduction
import ZilberPink.DeckPeriod

/-!
# Producing horizontal extensions on retracted spreads

When the spread retracts regularly, every loop of the
pulled-back moving system is geometric. Uniqueness then
identifies its action with any moving extension on the
chosen subgroup. The pulled-back flags give the required
equivariant horizontal filtration.
-/

namespace ZilberPink.Coordinates

open Arithmetic Function Set
noncomputable section

variable {A : ModelObj} {r : ℕ} {V : Variation A.M r} {z : A.X}
    {E : V.MonodromySplit A.smooth z} {D : FaithfulSpread A z}

namespace FaithfulSpread.MovingLift

variable (L : D.MovingLift E)

theorem action_eq (ρ : D.total →* Square ℚ E.s)
    (hr : ∀ a : D.geometric, ρ a.val = D.rational E.moving.variation a)
    (hb : ∀ t : L.H, E.E.PreservesBracket (ρ t.val)) :
    ∀ g : L.H, L.extension.matrixAction g = ρ g.val := by
  let R : E.AdjointExtension (insideRep (D.rational E.moving.variation) L.H) :=
    { action := matrixRep (ρ.comp L.H.subtype)
      restricts a := by
        change (ρ a.val.val).mulVecLin = _
        rw [hr (⟨a.val.val,a.property⟩ : D.geometric)]
        rfl
      bracket := hb }
  intro g
  apply Matrix.ext_iff_mulVec.mpr
  intro v
  rw [L.extension.matrixAction_mulVec,← L.unique R]
  rfl

theorem hasFlags_of_matrices (W : Variation D.S.M E.s) (hw : W.weight = 0)
    (hq : W.Q (D.i z) = E.moving.variation.Q z)
    (h : ∀ g : L.H, L.extension.matrixAction g = matrices W ℚ g.val) : L.HasFlags := by
  obtain ⟨F,hF⟩ := (Variation.exists_deckFiltration_iff (D.i z) (a := W.label)
    (W.integerPiMatrices (D.i z))).mpr ⟨W,hw,rfl,hq,rfl⟩
  refine ⟨W.label,F,fun g x p => ?_⟩
  let e := RationalChange.ofRepresentation L.extension.matrixAction g
  have he : e.l = (W.integerPiMatrices (D.i z) g.val).map (Int.castRingHom ℂ) := by
    change (L.extension.matrixAction g).map (algebraMap ℚ ℂ) = _
    rw [h]
    ext i j
    exact map_intCast (algebraMap ℚ ℂ) _
  exact e.step_image (F.polarized _).basis (F.polarized _).basis
    (fun k => by rw [he]; exact (hF g.val).2 x k) p

theorem hasFlags_of_same_image (W : Variation D.S.M E.s)
    (hw : W.pullback D.regular_i = E.moving.variation)
    (hi : range (W.integerPiMatrices (D.i z)) ⊆ range (E.moving.variation.integerPiMatrices z)) :
    L.HasFlags := by
  have hwt : W.weight = 0 := (congrArg Variation.weight hw).trans E.moving.weighted.weight
  apply L.hasFlags_of_matrices W hwt (congrArg (fun T => T.Q z) hw)
  have hr (a : D.geometric) : matrices W ℚ a.val = D.rational E.moving.variation a := by
    obtain ⟨g,rfl⟩ := D.splitExact.kernelEquiv.surjective a
    change (W.integerPiMatrices (D.i z) (D.toPointedSpread.fiberLoops g)).map (Int.castRingHom ℚ) =
      matrices E.moving.variation ℚ (D.splitExact.kernelEquiv.symm (D.splitExact.kernelEquiv g))
    rw [MulEquiv.symm_apply_apply,← hw,matrices,W.integerPiMatrices_pullback]
    rfl
  refine L.action_eq _ hr fun t => ?_
  have ht : matrices W ℚ t.val ∈ range (D.rational E.moving.variation) := by
    rw [D.range_rational]
    obtain ⟨g,hg⟩ := hi (mem_range_self t.val)
    exact ⟨g,congrArg (fun X : Square ℤ E.s => X.map (Int.castRingHom ℚ)) hg⟩
  obtain ⟨a,ha⟩ := ht
  let u : D.geometric.subgroupOf L.H := ⟨⟨a.val,L.contains a.property⟩,a.property⟩
  have hs := L.extension.matrixAction_preserves u.val
  rw [L.extension.matrixAction_restricts] at hs
  rw [← ha]
  exact hs

theorem hasFlags_of_retraction {g : D.S.X → A.X}
    (hg : D.S.M.RegularInCharts A.M g) (he : g ∘ D.i = id) : L.HasFlags :=
  L.hasFlags_of_same_image (E.moving.variation.pullback hg) (D.pullback_retraction hg he _)
    (D.range_retraction hg he _).subset

end FaithfulSpread.MovingLift

theorem ModelObj.exists_stable_horizontal_spread (A : ModelObj) (hs : A.M.StableOverAlgebraics) (z : A.X) :
    ∃ D : FaithfulSpread A z, ∀ (r : ℕ) (V : Variation A.M r), D.FiniteTraceOrbit V ∧
      ∀ E : V.MonodromySplit A.smooth z, Nonempty (D.MovingLift E) ∧ ∀ L : D.MovingLift E, L.HasFlags := by
  obtain ⟨D,g,hg,he⟩ := A.exists_retracted_spread hs z
  refine ⟨D,fun r V => ⟨D.finite_of_retraction hg he V,fun E => ?_⟩⟩
  exact ⟨(D.finite_iff_movingLift E).mp (D.finite_of_retraction hg he _),fun L => L.hasFlags_of_retraction hg he⟩

end
end ZilberPink.Coordinates
