import ZilberPink.LowFamilyWhole
import ZilberPink.ClosedFamilyGaugeClosure

/-!
# An unconditional closed locus of polarizable integral monodromy markings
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

theorem closed_possible (hm : D.stationary) : IsClosed (D.possible w a Q) := by
  apply isClosed_of_closure_subset
  intro b hb
  obtain ⟨c,V,S,e,_,hv,hs,hg,he,hu⟩ := D.nearby_member (Subset.refl _) hm hb
  have hp := (D.poles_near b).self_of_nhds
  rw [D.center] at hp
  have ht : MovingTests (Finset.univ.image (D.sites b.proj)) (D.X c.proj).w S := by
    rw [hp]
    exact ⟨(D.X b.proj).w,e.onPath,hm _ _,hg.change e,he.2⟩
  have hh := Carries.of_closure_general hs ht (D.sites b.proj).injective hu
  rw [hp] at hh
  exact (D.possible_iff_carries hm hg he hv).mpr hh

theorem marked_possible (hm : D.stationary) (hx : D.arithmeticMark) :
    LocallyMarked (fun c => (D.X c.proj).P) (D.possible w a Q) := by
  rintro c ⟨V,hv⟩
  obtain ⟨S,hs,hg⟩ := exists_generating_loops (D.X c.proj).P (D.X c.proj).w
  exact ⟨r,V,_,S,hx _,hs,D.near_possible_iff hm hs hg hv⟩

theorem interior_possible (hm : D.stationary) (hx : D.arithmeticMark)
    (ha : D.regularPoles) : IsClopen (interior (D.possible w a Q)) :=
  (D.marked_possible hm hx).clopen_interior
    (Atlas.lift ha (D.sheets (Mat r)).covering.isLocalHomeomorph) (D.closed_possible hm)

theorem propagated (hm : D.stationary) (hx : D.arithmeticMark) (ha : D.regularPoles)
    (hb : b ∈ interior (D.possible w a Q)) (hc : Joined b c) : c ∈ interior (D.possible w a Q) := by
  obtain ⟨p⟩ := hc
  exact (isPreconnected_range p.continuous).subset_isClopen (D.interior_possible hm hx ha) ⟨b,⟨0,p.source⟩,hb⟩ ⟨1,p.target⟩

theorem interior_off_low (hm : D.stationary) (hx : D.arithmeticMark) (hb : b ∈ D.possible w a Q)
    (E : Patch (fun z => (D.X z).P) b.proj k n l) (he : E.D.g E.b ∉ lowTuples n k) :
    b ∈ interior (D.possible w a Q) := by
  obtain ⟨F,hF,_⟩ := E.lift (D.sheets (Mat r)).covering.isLocalHomeomorph (y := b) rfl
  exact F.interior_of_nonexceptional (D.marked_possible hm hx) hb (hF.symm ▸ he)

end Family
end
end ZilberPink.Energy.Characters
