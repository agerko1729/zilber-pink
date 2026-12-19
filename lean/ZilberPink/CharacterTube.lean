import ZilberPink.CharacterFamily
import ZilberPink.PunctureTowerSquare
import ZilberPink.PunctureTowerLoops

/-!
# The marked family as a subspace of the trivial plane bundle
-/

namespace ZilberPink.Energy.Characters

open Function Set Filter
open scoped Topology
noncomputable section

open PathCover
namespace Family
variable {B : Type} [TopologicalSpace B] {q : ℕ} (D : Family B q)

abbrev Tube := {u : B × ℂ // u.2 ∈ punctured (D.X u.1).P}

def mark : C(B,D.Tube) := ⟨fun x => ⟨(x,(D.X x).w.val),(D.X x).w.2⟩,
  (continuous_id.prodMk D.basepoint).subtype_mk _⟩

def inclusion (x : B) : C(punctured (D.X x).P,D.Tube) :=
  ⟨fun z => ⟨(x,z.val),z.2⟩,(continuous_const.prodMk continuous_subtype_val).subtype_mk _⟩

def vertical (x : B) : (D.X x).G →* FundamentalGroup D.Tube (D.mark x) :=
  FundamentalGroup.map (D.inclusion x) (D.X x).w

def allSites (x : B) := insert (D.X x).w.val (D.X x).P

theorem range_marked {x y : B} (h : range (D.branch x y) = (D.X y).P) :
    range (D.marked x y) = D.allSites y := by
  ext z
  simp only [mem_range,allSites,Finset.mem_coe,Finset.mem_insert]
  constructor
  · rintro ⟨_|i,rfl⟩
    · exact .inl rfl
    exact .inr (show D.branch x y i ∈ ((D.X y).P : Set ℂ) from h ▸ mem_range_self i)
  rintro (rfl|hz)
  · exact ⟨none,rfl⟩
  obtain ⟨i,hi⟩ := show z ∈ range (D.branch x y) from h.symm ▸ hz
  exact ⟨some i,hi⟩

theorem slide {A : Type*} [TopologicalSpace A] (u : A → B) (hu : Continuous u) :
    Slide.Branches (D.allSites ∘ u) := by
  intro a
  let x := u a
  let e := (Equiv.ofInjective (D.marked x x) (D.marked_injective x)).trans
    (Equiv.setCongr (D.range_marked (D.local_branch x).self_of_nhds.2))
  let g := fun j t => D.marked x (u t) (e.symm j)
  refine ⟨g,fun j => ⟨(continuousAt_pi.mp (D.continuousAt_marked x) _).comp hu.continuousAt,
    congrArg Subtype.val (e.apply_symm_apply j)⟩,?_⟩
  filter_upwards [(hu.tendsto a).eventually (D.local_branch x)] with t ht
  apply Finset.coe_injective
  rw [Finset.coe_image,Finset.coe_univ,image_univ]
  change ((D.allSites (u t)) : Set ℂ) = range (D.marked x (u t) ∘ e.symm)
  rw [range_comp,range_eq_univ.mpr e.symm.surjective,image_univ,D.range_marked ht.2]

end Family

end
end ZilberPink.Energy.Characters
