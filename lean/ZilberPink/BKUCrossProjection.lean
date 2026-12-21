import ZilberPink.BKUCrossAxis
import ZilberPink.PairDropList

/-!
# A strict loss with both line images retained

The larger pair image has dimension two and the smaller one
has dimension one. This also treats inputs projecting to a
point on one axis, which cannot witness such a loss.
-/

namespace ZilberPink.Coordinates.LineProduct

open AffineLine Set WeightedVariation
noncomputable section
variable {B : ModelObj} {w : ℤ} {Z Y : Subvariety B.X}
    (a b : Axis B w)

theorem Axis.pair_rank_swap (Y : Subvariety B.X) :
    (b.pull.plus a.pull).V.data.a Y = (a.pull.plus b.pull).V.data.a Y := by
  have hl (U V : WeightedVariation B.M w) : (V.plus U).V.data.a Y ≤ (U.plus V).V.data.a Y :=
    (representation_pair (MovingField.right U V) (MovingField.left U V)).orbit_le Y
  exact (hl a.pull b.pull).antisymm (hl b.pull a.pull)

theorem Axis.drop_images (hle : Z ≤ Y)
    (ha : a.regular.imageClosure Z = a.regular.imageClosure Y)
    (hb : b.regular.imageClosure Z = b.regular.imageClosure Y)
    (hd : (b.pull.plus a.pull).V.data.a Z < (b.pull.plus a.pull).V.data.a Y) :
    (a.pair_regular b).imageClosure Y = whole _ ∧
      (a.pair_regular b).imageClosure Z ∈ a.curves b ∧ sdim ((a.pair_regular b).imageClosure Z) = 1 := by
  rw [a.pair_rank, a.pair_rank] at hd
  let M := model a.P
  let N := model b.P
  let H := a.pair_regular b
  have hl : H.imageClosure Z < H.imageClosure Y :=
    lt_of_le_of_ne (closure_mono (image_mono hle)) (fun he => hd.ne (congrArg _ he))
  have hm := sdim_strictMono (M.smooth_segre N (smooth a.P) (smooth b.P)).1
  have hg := hm hl
  have hi := hm.monotone (a.image_le_product b Y)
  rw [M.sdim_productVariety] at hi
  have hf := (M.regular_fst N).sdim_imageClosure_le (H.imageClosure Z)
  have hs := (M.regular_snd N).sdim_imageClosure_le (H.imageClosure Z)
  rw [a.fst_image, ha] at hf
  rw [a.snd_image, hb] at hs
  have h₁ : sdim (a.regular.imageClosure Y) ≤ 1 :=
    ((sdim_strictMono (smooth a.P).1).monotone (le_whole _)).trans_eq (sdim_whole a.P)
  have h₂ : sdim (b.regular.imageClosure Y) ≤ 1 :=
    ((sdim_strictMono (smooth b.P).1).monotone (le_whole _)).trans_eq (sdim_whole b.P)
  have hwhole : sdim (whole (M.Product N)) = 2 := by
    rw [← M.productVariety_whole N, M.sdim_productVariety, sdim_whole, sdim_whole]
    rfl
  change sdim (H.imageClosure Y) ≤ _ at hi
  have he : H.imageClosure Y = whole _ := by
    by_contra hn
    have := hm (lt_of_le_of_ne (le_whole _) hn)
    omega
  have hp : a.regular.imageClosure Z = whole _ := by
    rw [ha]
    by_contra hn
    have hh := sdim_strictMono (smooth a.P).1 (lt_of_le_of_ne (le_whole _) hn)
    rw [sdim_whole] at hh
    omega
  have hq : b.regular.imageClosure Z = whole _ := by
    rw [hb]
    by_contra hn
    have hh := sdim_strictMono (smooth b.P).1 (lt_of_le_of_ne (le_whole _) hn)
    rw [sdim_whole] at hh
    omega
  refine ⟨he, ⟨(a.fst_image b Z).trans hp, (a.snd_image b Z).trans hq, he ▸ hd⟩, ?_⟩
  change sdim (H.imageClosure Z) = 1
  omega

/-- Only pairs with dominant joint projection on the original
input need a curve bound. Either order suffices. -/
def FinitePairs (L : List (Axis B w)) (Y : Subvariety B.X) : Prop :=
  ∀ a ∈ L, ∀ b ∈ L, (a.pair_regular b).imageClosure Y = whole _ →
    (a.curves b).Finite ∨ (b.curves a).Finite

end
end ZilberPink.Coordinates.LineProduct
