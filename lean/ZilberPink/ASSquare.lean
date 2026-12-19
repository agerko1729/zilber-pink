import ZilberPink.ASInvariant
import ZilberPink.GOTransport
import ZilberPink.SPSmooth
import ZilberPink.SPVariety

/-!
# An integral variation on the square

In reference coordinates it is the span of the loop
matrices inside the Hom from the first factor to the second.
-/

namespace ZilberPink.Coordinates.Variation

open Set HodgeSum ProjectiveModel

variable {X : Type} [TopologicalSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) (z : X)

noncomputable def squarePair : Variation (M.segre M) (r + r) :=
  (V.pullback (M.regular_fst M)).directSum (V.pullback (M.regular_snd M)) rfl

theorem squarePair_transport {x y : M.Product M} (γ : Path ((M.segre M).point x) ((M.segre M).point y)) :
    (V.squarePair.transportChange γ).l =
      block (V.transportChange ((M.regular_fst M).onPath γ)).l (V.transportChange ((M.regular_snd M).onPath γ)).l := by
  rw [squarePair, directSum_transport, pullback_transportChange, pullback_transportChange]

theorem squarePair_right (γ : Path (M.point z) (M.point z)) :
    (V.squarePair.transportChange ((M.regular_mk_left M z).onPath γ)).l = block 1 (V.transportChange γ).l := by
  have hl : (M.regular_fst M).onPath ((M.regular_mk_left M z).onPath γ) = Path.refl (M.point z) := by
    apply Path.ext
    rfl
  have hr : (M.regular_snd M).onPath ((M.regular_mk_left M z).onPath γ) = γ := by
    apply Path.ext
    rfl
  rw [V.squarePair_transport, hl, hr, V.transportChange_refl_l]

theorem squarePair_left (γ : Path (M.point z) (M.point z)) :
    (V.squarePair.transportChange ((M.regular_mk_right M z).onPath γ)).l = block (V.transportChange γ).l 1 := by
  have hl : (M.regular_snd M).onPath ((M.regular_mk_right M z).onPath γ) = Path.refl (M.point z) := by
    apply Path.ext
    rfl
  have hr : (M.regular_fst M).onPath ((M.regular_mk_right M z).onPath γ) = γ := by
    apply Path.ext
    rfl
  rw [V.squarePair_transport, hl, hr, V.transportChange_refl_l]

variable [IrreducibleSpace X] (hs : M.Smooth)

structure SquareSpan where
  s : ℕ
  E : IntegralEmbedding ((r + r) * (r + r)) s
  space : E.space = EndHodge.subspace (V.homSpan z)
  sub : (V.squarePair.based (M.smooth_segre M hs hs) ⟨z, z⟩).endomorphisms.Subsystem E

theorem exists_squareSpan (h : V.FullMonodromyLie hs z) : Nonempty (V.SquareSpan z hs) := by
  let y : M.Product M := ⟨z, z⟩
  have hp := M.smooth_segre M hs hs
  have h₁ : DenseRange (Product.fst : M.Product M → X) :=
    Function.Surjective.denseRange fun x => ⟨⟨x, z⟩, rfl⟩
  have h₂ : DenseRange (Product.snd : M.Product M → X) :=
    Function.Surjective.denseRange fun x => ⟨⟨z, x⟩, rfl⟩
  obtain ⟨s, E, he, ⟨U⟩⟩ := V.exists_homSpan_subsystem z (V.pullback (M.regular_fst M))
    (V.pullback (M.regular_snd M)) rfl y hp
    ((V.pullback_genericGroup (M.regular_fst M) hs hp h₁ y).subset.trans h.generic_le)
    ((V.pullback_genericGroup (M.regular_snd M) hs hp h₂ y).subset.trans h.generic_le)
    (V.pullback_monodromyGroup_le (M.regular_fst M) y)
    (V.pullback_monodromyGroup_le (M.regular_snd M) y)
  exact ⟨s, E, he, U⟩

end ZilberPink.Coordinates.Variation
