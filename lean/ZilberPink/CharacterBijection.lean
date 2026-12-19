import ZilberPink.CharacterProjected

/-!
# Equality of finite degrees makes reduction one-to-one over every point
-/

namespace ZilberPink.Energy.Characters

open Function Set Filter
open scoped Topology
noncomputable section

private theorem fiberwise {E E' B : Type*} (f : E → E') (π : E → B) (π' : E' → B)
    (hc : ∀ x, π' (f x) = π x) (hon : Surjective f)
    (h : ∀ z, (π ⁻¹' {z}).Finite ∧ (π ⁻¹' {z}).ncard = (π' ⁻¹' {z}).ncard) : Injective f := by
  intro x y he
  let U := π ⁻¹' {π x}
  let V := π' ⁻¹' {π x}
  let g : U → V := fun z => ⟨f z,(hc _).trans z.property⟩
  have hs : Surjective g := by
    intro t
    obtain ⟨z,hz⟩ := hon t.val
    refine ⟨⟨z,?_⟩,Subtype.ext hz⟩
    change π z = π x
    rw [← hc,hz]
    exact t.property
  letI := (h (π x)).1.to_subtype
  letI := Finite.of_surjective g hs
  letI := Fintype.ofFinite U
  letI := Fintype.ofFinite V
  have hh : Fintype.card U = Fintype.card V := by
    simpa only [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq] using (h (π x)).2
  have hi := ((Fintype.bijective_iff_surjective_and_card g).mpr ⟨hs,hh⟩).1
  have hy : y ∈ U := (hc y).symm.trans ((congrArg π' he.symm).trans (hc x))
  exact congrArg Subtype.val (hi (show g ⟨x,rfl⟩ = g ⟨y,hy⟩ from Subtype.ext he))

open PathCover Hermitian Cut
variable {B : Type} [TopologicalSpace B] [LocPathConnectedSpace B] {P : Finset ℂ}
    {q : ℕ} (D : Family B q) {A : Type} (b : (D.sheets A).Total)
    (π : B → punctured P) (hc : IsCoveringMap π)

namespace Family

include hc in
theorem bijective_of_equal_degree {C : Type} (f : A → C)
    (h : (D.fiber b π).Finite) (h' : (D.fiber (D.mapRaw f b) π).Finite)
    (he : (D.fiber b π).ncard = (D.fiber (D.mapRaw f b) π).ncard) :
    Bijective (D.mapSystem f b) := by
  have hs := D.surjective_mapSystem b f
  refine ⟨fiberwise _ (D.projected b π) (D.projected (D.mapRaw f b) π) (fun _ => rfl) hs ?_,hs⟩
  intro z
  obtain ⟨hf,hz⟩ := D.all_fibers b π hc h z
  exact ⟨hf,hz.trans (he.trans (D.all_fibers _ π hc h' z).2.symm)⟩

end Family

end
end ZilberPink.Energy.Characters
