import ZilberPink.PunctureTowerDiagram

/-!
# Iterating fiber injection up a tower of punctured planes
-/

namespace ZilberPink.PathCover.PolynomialOpen

open Set Coordinates

noncomputable section

variable {X B : Type*} [TopologicalSpace X] {D U : Set X} (h : D ⊆ U) (φ : U → B) (b : B)

private def fiberHomeo (he : ∀ x : U, φ x = b ↔ x.val ∈ D) : {x // φ x = b} ≃ₜ D where
  toFun t := ⟨t.val.val,(he _).mp t.property⟩
  invFun t := ⟨inclusion h t,(he _).mpr t.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (inclusion h).continuous.subtype_mk _

private theorem reflects_iff_fiber (he : ∀ x : U, φ x = b ↔ x.val ∈ D) :
    (∀ t, ReflectsAt (fiberIncl φ b) t) ↔ (∀ t, ReflectsAt (inclusion h) t) := by
  let E := fiberHomeo h φ b he
  exact ⟨fun ha t => (reflectsAt_homeo E.symm t).comp (ha _),fun ha t => (reflectsAt_homeo E t).comp (ha _)⟩

theorem fiberInjective_tube {n : ℕ} {U : Set (Vec n)} {f : Polynomial (Poly n)}
    (hm : f.Monic) (hg : U ⊆ good f) (ψ : Vec n → B) (hi : FiberInjective (fun x : U => ψ x.val)) :
    FiberInjective (fun y : tube (k := 0) U f => ψ (Fin.tail y.val)) := by
  intro b
  let D := {x ∈ U | ψ x = b}
  have h : D ⊆ U := fun _ hx => hx.1
  have he (x : U) : ψ x.val = b ↔ x.val ∈ D := ⟨fun he => ⟨x.property,he⟩,And.right⟩
  have ht := (reflects_iff_fiber h _ b he).mp (hi b)
  have hs : tube (k := 0) D f ⊆ tube (k := 0) U f := fun _ hx => ⟨h hx.1,hx.2⟩
  have he' (y : tube (k := 0) U f) : ψ (Fin.tail y.val) = b ↔ y.val ∈ tube (k := 0) D f :=
    ⟨fun h => ⟨⟨y.property.1,h⟩,y.property.2⟩,fun h => h.1.2⟩
  exact (reflects_iff_fiber hs _ b he').mpr (reflects_tube h hm hg ht)

end
end ZilberPink.PathCover.PolynomialOpen
