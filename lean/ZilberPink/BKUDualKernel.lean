import ZilberPink.BKUAnchorSimpleIdeal
import ZilberPink.TransvectionBlock

/-!
# The kernels of a proper subdirect sum of rational Lie algebras
-/

namespace ZilberPink.Coordinates.DualLie

open HodgeSum Transvection
noncomputable section

variable {r s : ℕ} {A : Submodule ℂ (Mat r)} {B : Submodule ℂ (Mat s)}
    {J : Submodule ℂ (Mat (s+r))}

structure ProperGraph (A : Submodule ℂ (Mat r)) (B : Submodule ℂ (Mat s))
    (J : Submodule ℂ (Mat (s+r))) : Prop where
  rational : RationalSpace J
  closed : ∀ X ∈ J, ∀ Y ∈ J, X*Y-Y*X ∈ J
  decompose : ∀ X ∈ J, ∃ Y ∈ A, ∃ Z ∈ B, X = block Z Y
  ontoFirst : ∀ X ∈ A, ∃ Y ∈ B, block Y X ∈ J
  ontoSecond : ∀ Y ∈ B, ∃ X ∈ A, block Y X ∈ J
  proper : ¬ (∀ X ∈ A, ∀ Y ∈ B, block Y X ∈ J)

namespace ProperGraph

variable (h : ProperGraph A B J)
include h

theorem of_block {X : Mat r} {Y : Mat s} (hxy : block Y X ∈ J) : X ∈ A ∧ Y ∈ B := by
  obtain ⟨U,hu,T,ht,he⟩ := h.decompose _ hxy
  have he' : (Y,X) = (T,U) := injective_blocks he
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj he'
  exact ⟨hu,ht⟩

theorem first_eq_zero (hs : NoProperRationalIdeal A) {X : Mat r}
    (hx : block (0 : Mat s) X ∈ J) : X = 0 := by
  let I := J.comap ((blocks s r).comp (LinearMap.inr ℂ (Mat s) (Mat r)))
  have hr : RationalSpace I := by
    intro σ T hT
    have he : (block (0 : Mat s) T).map σ.toRingHom ∈ J := h.rational σ _ hT
    change block (0 : Mat s) (T.map σ) ∈ J
    simpa only [block_map,Matrix.map_zero _ (map_zero _)] using he
  have hi : I ≤ A := fun _ ht => (h.of_block ht).1
  have hbr : ∀ Y ∈ A, ∀ T ∈ I, Y*T-T*Y ∈ I := by
    intro Y hY T hT
    obtain ⟨W,_,hw⟩ := h.ontoFirst Y hY
    have he := h.closed _ hw (block (0 : Mat s) T) hT
    change block (0 : Mat s) (Y*T-T*Y) ∈ J
    simpa only [block_mul,block_sub,mul_zero,zero_mul,sub_self] using he
  rcases hs I hr hi hbr with he | he
  · exact he.le hx
  exfalso
  apply h.proper
  intro T hT W hW
  obtain ⟨U,hu,he'⟩ := h.ontoSecond W hW
  have hk : block (0 : Mat s) (U-T) ∈ J := he.ge (A.sub_mem hu hT)
  simpa only [block_sub,sub_zero,sub_sub_cancel] using J.sub_mem he' hk

theorem second_eq_zero (hs : NoProperRationalIdeal B) {Y : Mat s}
    (hy : block Y (0 : Mat r) ∈ J) : Y = 0 := by
  let I := J.comap ((blocks s r).comp (LinearMap.inl ℂ (Mat s) (Mat r)))
  have hr : RationalSpace I := by
    intro σ T hT
    have he : (block T (0 : Mat r)).map σ.toRingHom ∈ J := h.rational σ _ hT
    change block (T.map σ) (0 : Mat r) ∈ J
    simpa only [block_map,Matrix.map_zero _ (map_zero _)] using he
  have hi : I ≤ B := fun _ ht => (h.of_block ht).2
  have hbr : ∀ Y ∈ B, ∀ T ∈ I, Y*T-T*Y ∈ I := by
    intro Y hY T hT
    obtain ⟨W,_,hw⟩ := h.ontoSecond Y hY
    have he := h.closed _ hw (block T (0 : Mat r)) hT
    change block (Y*T-T*Y) (0 : Mat r) ∈ J
    simpa only [block_mul,block_sub,mul_zero,zero_mul,sub_self] using he
  rcases hs I hr hi hbr with he | he
  · exact he.le hy
  exfalso
  apply h.proper
  intro W hW T hT
  obtain ⟨U,hu,he'⟩ := h.ontoFirst W hW
  have hk : block (U-T) (0 : Mat r) ∈ J := he.ge (B.sub_mem hu hT)
  simpa only [block_sub,sub_zero,sub_sub_cancel] using J.sub_mem he' hk

end ProperGraph
end
end ZilberPink.Coordinates.DualLie
