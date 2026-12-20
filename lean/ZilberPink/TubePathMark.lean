import ZilberPink.TubePathAlgebra
import ZilberPink.TubePathTracking
import ZilberPink.LowFamilyLift

/-!
# The character at the far end of a path
-/

namespace ZilberPink.Energy.Characters

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates PathCover Fuchsian Fuchsian.Infinitesimal

namespace Family

variable {B : Type} [TopologicalSpace B] {q r : ℕ} (D : Family B q) {x y : B}

open Arcs Path.Homotopic.Quotient AffineLine
variable {A : Type} {χ : (D.X x).G → A} {χ' : (D.X y).G → A}

abbrev Across (χ : (D.X x).G → A) (χ' : (D.X y).G → A) :=
  Path (⟨x,χ⟩ : (D.sheets A).Total) ⟨y,χ'⟩

def key (γ : D.Across χ χ') : Arc (D.mark x) (D.mark y) :=
  Path.Homotopic.Quotient.mk ((γ.map (D.sheets A).continuous_proj).map D.mark.continuous)

theorem key_symm (γ : D.Across χ χ') : D.key γ.symm = (D.key γ).symm := rfl

theorem before_key (γ : D.Across χ χ') (a : (D.X y).G) :
    ∃ b : (D.X x).G, χ b = χ' a ∧ before (D.key γ) (D.vertical y a) = D.vertical x b := by
  obtain ⟨b,hb,he⟩ := D.tracks_edge γ.symm a
  exact ⟨b,hb,before_of_symm he⟩

theorem range_across (γ : D.Across χ χ') : range χ = range χ' := by
  apply Subset.antisymm
  · rintro _ ⟨a,rfl⟩
    obtain ⟨b,hb,_⟩ := D.before_key γ.symm a
    exact ⟨b,hb⟩
  rintro _ ⟨a,rfl⟩
  obtain ⟨b,hb,_⟩ := D.before_key γ a
  exact ⟨b,hb⟩

theorem exists_across (χ : (D.X x).G → A) (γ : Path x y) :
    ∃ χ' : (D.X y).G → A, ∃ δ : D.Across χ χ', δ.map (D.sheets A).continuous_proj = γ := by
  let H := (D.sheets A).covering
  let F := H.liftPath γ.toContinuousMap ⟨x,χ⟩ γ.source
  have he (t) : (F t).proj = γ t := congrFun (H.liftPath_lifts γ.toContinuousMap ⟨x,χ⟩ γ.source) t
  have hd : ∃ χ', F 1 = ⟨y,χ'⟩ := by
    have hv := (he 1).trans γ.target
    generalize F 1 = u at hv ⊢
    obtain ⟨z,k⟩ := u
    change z = y at hv
    subst z
    exact ⟨k,rfl⟩
  obtain ⟨χ',hh⟩ := hd
  let δ : D.Across χ χ' := ⟨F,H.liftPath_zero ..,hh⟩
  exact ⟨χ',δ,by ext t; exact he t⟩

end Family
end
end ZilberPink.Energy.Characters
