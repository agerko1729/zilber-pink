import ZilberPink.LowFamilyLimit
import ZilberPink.ClosedFamilyClosure

/-!
# Closedness of the supported locus on the whole covering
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

theorem closed_supported (hm : D.stationary) (hL : Polarized w a Q L) : IsClosed (D.supported w a Q L) := by
  apply isClosed_of_closure_subset
  intro b hb
  obtain ⟨c,V,S,e,hc,hv,hs,hg,he,hu⟩ := D.nearby_witness hm hb
  have hp := (D.poles_near b).self_of_nhds
  rw [D.center] at hp
  have ht : MovingTests (Finset.univ.image (D.sites b.proj)) (D.X c.proj).w S := by
    rw [hp]
    exact ⟨(D.X b.proj).w,e.onPath,hm _ _,hg.change e,he.2⟩
  have hB : Polarized V.weight V.label (form V (D.X c.proj).w) L := by
    rw [hv.1,hv.2.1,hv.2.2.1];exact hL
  have hr : torusOperator V.weight V.label L Complex.I ∈
      Submodule.span ℂ (range (V.loopMatrices (classicalLine _) (D.X c.proj).w)) := by
    rw [hv.1,hv.2.1,funext hv.2.2.2];exact hc.2
  have hh := Carries.of_closure hs hg ht (D.sites b.proj).injective hB hr hu
  rw [hp] at hh
  exact ⟨(D.possible_iff_carries hm hg he hv).mpr hh,(D.aligned_range he).symm ▸ hc.2⟩

end Family
end
end ZilberPink.Energy.Characters
