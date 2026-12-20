import ZilberPink.LowFamilyMoving
import ZilberPink.AdherenceDatum

/-!
# Geometric orbit comparison using only a frequently supported marking
-/

namespace ZilberPink.Energy.Characters

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates PathCover Fuchsian Fuchsian.Infinitesimal

namespace Family

variable {B : Type} [TopologicalSpace B] {q r : ℕ} (D : Family B q) {x y : B}

open BoundaryFamily Equations.Filtered AffineLine
variable {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
    {b c d : (D.sheets (Mat r)).Total} {S : Set (Path (D.X b.proj).w (D.X b.proj).w)}

variable {L : Mat r}

open Configuration Equations.Filtered.Exceptional
variable {k n l : ℕ}

variable [LocPathConnectedSpace B] (V : Variation (model (D.X x).P) r)
    {R : Set (Path (D.X x).w (D.X x).w)}

theorem finite_hodge_near (hm : D.stationary) (hs : R.Finite) (hg : Generates R)
    (h : ∃ᶠ y in 𝓝 x, Carries V (D.X x).w R (D.X y).P ∧
      ∀ W : Variation (model (D.X y).P) r, D.FiniteHodgeOrbit y W) : D.FiniteHodgeOrbit x V := by
  let b := D.hodgeSheet x V
  let Q := form V (D.X x).w
  have hv : D.represents b V.weight V.label Q V := ⟨rfl,rfl,rfl,fun _ => rfl⟩
  letI := Equation.path_local (D.sheets (Mat r)).covering.isLocalHomeomorph
  have hj : ∀ᶠ c in 𝓝 b, Joined b c := (IsOpen.pathComponent b).mem_nhds (Joined.refl _)
  have h' := (D.sheets (Mat r)).covering.isOpenMap.image_mem_nhds
    (hj.and (D.near_possible_iff hm hs hg hv))
  obtain ⟨_,⟨hc,hw⟩,c,⟨hj,he⟩,rfl⟩ := (h.and_eventually h').exists
  obtain ⟨W,_,_,_,he'⟩ := he.mpr hc
  have hc : D.hodgeSheet c.proj W = c := congrArg (Sheets.Total.mk c.proj) (funext he')
  have hi := D.hodge_index.mp (hw W)
  rw [hc,Subgroup.finiteIndex_iff] at hi
  apply D.hodge_index.mpr
  have ht : Joined (D.mapRaw readTrace b) (D.mapRaw readTrace c) :=
    ⟨hj.some.map (D.continuous_mapRaw readTrace)⟩
  rw [Subgroup.finiteIndex_iff,D.index_joined ht]
  exact hi

end Family
end
end ZilberPink.Energy.Characters
