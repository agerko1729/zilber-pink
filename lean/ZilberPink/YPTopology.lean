import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# The topology of based path classes

A neighborhood contains all extensions of the given path
class within some open neighborhood of its endpoint.
Prefixing a loop defines a right action, since the product
in the fundamental group follows the right factor first.
-/

namespace ZilberPink.PathCover

open Set
open Path.Homotopic.Quotient

variable {X : Type*} [TopologicalSpace X] (z : X)

structure Total where
  proj : X
  path : Path.Homotopic.Quotient z proj

def point : Total z := ⟨z,.refl z⟩

variable {z}

noncomputable def extend (p : Total z) {y : X} (γ : Path p.proj y) : Total z :=
  ⟨y,p.path.trans (.mk γ)⟩

noncomputable def deck (a : FundamentalGroup X z) (p : Total z) : Total z :=
  ⟨p.proj,a.toPath.trans p.path⟩

theorem deck_one (p : Total z) : deck 1 p = p :=
  congrArg (Total.mk p.proj) (refl_trans p.path)

theorem deck_mul (a b : FundamentalGroup X z) (p : Total z) :
    deck (a * b) p = deck b (deck a p) :=
  congrArg (Total.mk p.proj) (trans_assoc b.toPath a.toPath p.path)

theorem deck_injective (p : Total z) : Function.Injective fun a => deck a p := by
  intro a b h
  have he : a.toPath.trans p.path = b.toPath.trans p.path := by
    simpa only [deck,Total.mk.injEq,true_and,heq_eq_eq] using h
  change a.toPath = b.toPath
  simpa only [trans_assoc,trans_symm,trans_refl] using congrArg (fun g => g.trans p.path.symm) he

theorem deck_transitive (p q : Total z) (h : p.proj = q.proj) : ∃ a, deck a p = q := by
  rcases p with ⟨x,p⟩
  rcases q with ⟨y,q⟩
  change x = y at h
  subst y
  refine ⟨.fromPath (q.trans p.symm),?_⟩
  change Total.mk x ((q.trans p.symm).trans p) = Total.mk x q
  rw [trans_assoc,symm_trans,trans_refl]

theorem deck_extend (a : FundamentalGroup X z) (p : Total z) {y : X} (γ : Path p.proj y) :
    deck a (extend p γ) = extend (deck a p) γ :=
  congrArg (Total.mk y) (trans_assoc a.toPath p.path (.mk γ)).symm

instance : TopologicalSpace (Total z) where
  IsOpen S := ∀ p ∈ S, ∃ U : Set X, IsOpen U ∧ p.proj ∈ U ∧
    ∀ (y : X) (γ : Path p.proj y), range γ ⊆ U → extend p γ ∈ S
  isOpen_univ := fun _ _ => ⟨univ,isOpen_univ,mem_univ _,fun _ _ _ => mem_univ _⟩
  isOpen_inter := by
    intro S T hS hT p hp
    obtain ⟨U,hu,hu',hu''⟩ := hS p hp.1
    obtain ⟨V,hv,hv',hv''⟩ := hT p hp.2
    exact ⟨U ∩ V,hu.inter hv,⟨hu',hv'⟩,fun y γ h =>
      ⟨hu'' y γ (h.trans inter_subset_left),hv'' y γ (h.trans inter_subset_right)⟩⟩
  isOpen_sUnion := by
    rintro S hS p ⟨T,hT,hp⟩
    obtain ⟨U,hu,hx,hh⟩ := hS _ hT p hp
    exact ⟨U,hu,hx,fun y γ h => ⟨T,hT,hh y γ h⟩⟩

theorem continuous_proj : Continuous (Total.proj (z := z)) :=
  continuous_def.mpr fun _ h _ hx => ⟨_,h,hx,fun _ γ hγ => hγ ⟨1,γ.target⟩⟩

theorem continuous_deck (a : FundamentalGroup X z) : Continuous (deck a) := by
  refine continuous_def.mpr fun S hS p hp => ?_
  obtain ⟨U,ho,hu,hh⟩ := hS (deck a p) hp
  refine ⟨U,ho,hu,fun y γ hγ => ?_⟩
  change deck a (extend p γ) ∈ S
  rw [deck_extend]
  exact hh y γ hγ

theorem proj_surjective [PathConnectedSpace X] : Function.Surjective (Total.proj (z := z)) :=
  fun x => ⟨⟨x,.mk (PathConnectedSpace.somePath z x)⟩,rfl⟩

end ZilberPink.PathCover
