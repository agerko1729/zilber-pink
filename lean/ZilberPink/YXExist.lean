import ZilberPink.YXLocalMetric
import ZilberPink.YXVertical
import ZilberPink.YXBounds

/-!
# Existence of a smooth equivariant positive metric

No assertion of finite energy at a puncture is needed
for the estimate on the compact core.
-/

namespace ZilberPink.Energy.Hermitian

open Set Matrix
open scoped ComplexOrder Matrix.Norms.Elementwise

variable {F Ω : Type*} [Group F] [TopologicalSpace Ω] {X : FlatCover F Ω}
    (hd : RightDeck X) {r : ℕ} (ρ : F →* Mat r)

include hd

theorem exists_metric_of_sheets (S T : Sheet X) (hu : X.base ⊆ S.region ∪ T.region) :
    Nonempty (FlatMetric X ρ) := by
  obtain ⟨a, b, hab⟩ := Cut.weights S.open_region T.open_region hu
  let V := fun p z => S.part a ρ p z + T.part b ρ p z
  refine ⟨⟨fun p => V p (X.z p), ?_, V, ?_, ?_, ?_⟩⟩
  · intro p
    dsimp only [V]
    rcases hab _ (X.proj p).property with h | h
    · have h₁ := S.pos_part a ρ p h
      rcases T.pos_or_zero b ρ p (X.z p) with h₂ | h₂
      · exact h₁.add h₂
      rwa [h₂, add_zero]
    have h₂ := T.pos_part b ρ p h
    rcases S.pos_or_zero a ρ p (X.z p) with h₁ | h₁
    · exact h₁.add h₂
    rwa [h₁, zero_add]
  · exact fun p => ((S.smooth_part a ρ p).add (T.smooth_part b ρ p)).contDiffAt
  · intro p
    filter_upwards [S.part_nearby a ρ hd p, T.part_nearby b ρ hd p] with q hq hk
    exact congrArg₂ (· + ·) hq hk
  · intro g p
    change V (X.deck g p) (X.z (X.deck g p)) = pull (ρ g) (V p (X.z p))
    rw [show V p (X.z p) = S.part a ρ p (X.z p) + T.part b ρ p (X.z p) from rfl, map_add]
    exact congrArg₂ (· + ·) (S.part_deck a ρ hd p g) (T.part_deck b ρ hd p g)

theorem exists_metric {A : Cut.Axis} {P : Finset ℂ} {p : Ω} {R ε : ℝ}
    (h : Cut.Bounds P (X.z p) R ε A) (he : X.base = (P : Set ℂ)ᶜ) :
    Nonempty (FlatMetric X ρ) := by
  obtain ⟨S, hs, _⟩ := A.exists_sheet X he h.above h.regular.1
  obtain ⟨T, ht, _⟩ := A.exists_sheet X he h.below h.regular.2
  apply exists_metric_of_sheets hd ρ S T
  rw [he, hs, ht]
  exact A.safe_covers P h.injective

end ZilberPink.Energy.Hermitian
