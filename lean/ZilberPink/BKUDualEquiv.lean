import ZilberPink.BKUDualKernel

/-! A proper rational subdirect sum between rational simple Lie algebras is a graph. -/

namespace ZilberPink.Coordinates.DualLie.ProperGraph

open HodgeSum Transvection
noncomputable section

variable {r s : ℕ} {A : Submodule ℂ (Mat r)} {B : Submodule ℂ (Mat s)}
    {J : Submodule ℂ (Mat (s+r))} (h : ProperGraph A B J)
include h

theorem unique_second (hs : NoProperRationalIdeal B) {X : Mat r} {Y Y' : Mat s}
    (h₁ : block Y X ∈ J) (h₂ : block Y' X ∈ J) : Y = Y' := by
  apply sub_eq_zero.mp
  exact h.second_eq_zero hs (by simpa only [block_sub,sub_self] using J.sub_mem h₁ h₂)

theorem exists_equiv (ha : NoProperRationalIdeal A) (hb : NoProperRationalIdeal B) :
    ∃ f : A ≃ₗ[ℂ] B, ∀ X : A, block (f X).val X.val ∈ J := by
  have hg (X : A) : ∃ Y : B, block Y.val X.val ∈ J := by
    obtain ⟨Y,hY,he⟩ := h.ontoFirst _ X.property
    exact ⟨⟨Y,hY⟩,he⟩
  choose g hg using hg
  let f : A →ₗ[ℂ] B :=
    { toFun := g
      map_add' := by
        intro X Y
        apply Subtype.ext
        apply h.unique_second hb (hg (X+Y))
        change (blocks s r) (((g X).val,X.val) + ((g Y).val,Y.val)) ∈ J
        rw [map_add]
        exact J.add_mem (hg X) (hg Y)
      map_smul' := by
        intro c X
        apply Subtype.ext
        apply h.unique_second hb (hg (c • X))
        change (blocks s r) (c • ((g X).val,X.val)) ∈ J
        rw [map_smul]
        exact J.smul_mem c (hg X) }
  have hi : Function.Injective f := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro X hX
    have he := hg X
    change g X = 0 at hX
    rw [hX] at he
    exact Subtype.ext (h.first_eq_zero ha he)
  have hs : Function.Surjective f := by
    intro Y
    obtain ⟨X,hX,he⟩ := h.ontoSecond _ Y.property
    exact ⟨⟨X,hX⟩,Subtype.ext (h.unique_second hb (hg ⟨X,hX⟩) he)⟩
  exact ⟨LinearEquiv.ofBijective f ⟨hi,hs⟩,hg⟩

end
end ZilberPink.Coordinates.DualLie.ProperGraph
