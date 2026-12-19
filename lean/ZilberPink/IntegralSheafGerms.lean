import ZilberPink.IntegralSheafMarking

/-!
# Germs of flat sections and their values
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

open TopologicalSpace CategoryTheory Opposite

namespace LatticeSheaf

variable {B : TopCat.{0}} {r : ℕ}

variable (T : B → B → Change r) {U V : Opens B} {x : B}

theorem germ_iff_value (hx : x ∈ U) (hy : x ∈ V) (f : sections T U) (g : sections T V) :
    (presheaf T).germ U x hx f = (presheaf T).germ V x hy g ↔ f.1 ⟨x,hx⟩ = g.1 ⟨x,hy⟩ := by
  constructor
  · intro h
    obtain ⟨W,hw,i,j,he⟩ := (presheaf T).germ_eq x hx hy f g h
    exact congrArg (fun u : sections T W => u.1 ⟨x,hw⟩) he
  intro he
  have hh : ∀ᶠ y in 𝓝 x, ∃ hu : y ∈ U, ∃ hv : y ∈ V, f.1 ⟨y,hu⟩ = g.1 ⟨y,hv⟩ := by
    filter_upwards [U.isOpen.mem_nhds hx,V.isOpen.mem_nhds hy,f.2 ⟨x,hx⟩,g.2 ⟨x,hy⟩] with y hu hv hf hg
    exact ⟨hu,hv,(hf hu).trans (he ▸ (hg hv).symm)⟩
  obtain ⟨S,hS,ho,hs⟩ := mem_nhds_iff.mp hh
  let W : Opens B := ⟨S,ho⟩
  let i : W ⟶ U := homOfLE fun _ h => (hS h).choose
  let j : W ⟶ V := homOfLE fun _ h => (hS h).choose_spec.choose
  apply (presheaf T).germ_ext W hs i j
  exact Subtype.ext (funext fun y : W => (hS y.property).choose_spec.choose_spec)

/-- A family of flat sections is a marking when evaluation in
each fiber is a bijection. -/
def markingOfValues (L : Fiber r →+ sections T U)
    (h : ∀ u : U, Bijective (fun v => (L v).1 u)) : Marking (presheaf T) r U where
  basisSections := L
  bijective x hx := by
    refine ⟨fun a b he => (h ⟨x,hx⟩).1 ((germ_iff_value T hx hx _ _).mp he),fun g => ?_⟩
    obtain ⟨V,hy,f,rfl⟩ := (presheaf T).exists_germ_eq g
    let s : sections T V := f
    obtain ⟨v,hv⟩ := (h ⟨x,hx⟩).2 (s.1 ⟨x,hy⟩)
    exact ⟨v,(germ_iff_value T hx hy _ _).mpr hv⟩

end LatticeSheaf
end
end ZilberPink.Coordinates
