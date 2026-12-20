import ZilberPink.BoundaryCMFree
import ZilberPink.BoundaryCMPoint

/-!
# Finiteness outside the loci with at most two free modular parameters
-/

namespace ZilberPink.Legendre.RealCM.Boundary

open Function Set Filter
open scoped Topology
noncomputable section

open CuspBalance Coordinates
variable {k : ℕ}

open Factors ModelObj TriangleCusp AffineLine
variable {Y : Subvariety (power k).X}

variable {A : Set (Vec k)} {C : Set ℂ}

/-- At most two of the coordinates of each boundary point can be
infinite or have finite value outside the designated set. -/
def Narrow (A : Set (Vec k)) (C : Set ℂ) : Prop :=
  ∀ (s : Finset (Fin k)) (j : Fin k), j ∈ s → ∀ y ∈ hull (chart s A), y j = 0 →
    ∃ F : Finset (Fin k), F.card ≤ 2 ∧ ∀ l ∉ F, (l ∈ s → y l ≠ 0) ∧ flip s y l ∈ C

theorem Narrow.finite_off_slices (h : Narrow A C) (hc : C.Countable) :
    (simultaneous {v ∈ A | ¬FewFree (C ∩ (jInvariant '' exceptional)) v}).Finite := by
  by_contra hn
  obtain ⟨s,j,hj,y,hy,hz,u,hu,_,he⟩ := boundary_point hn (hc.union (hc.image Inv.inv))
  have hh : y ∈ hull (chart s A) := hull_mono (chart_mono s (fun _ hv => hv.1)) hy
  obtain ⟨F,hF,hv⟩ := h s j hj y hh hz
  apply hu.2.2
  refine ⟨F,hF,fun i hi => ⟨?_,_,hu.1 i,rfl⟩⟩
  obtain ⟨hl,hc'⟩ := hv i hi
  have ha : y i ∈ C ∪ (Inv.inv '' C) := by
    by_cases ht : i ∈ s
    · exact .inr ⟨flip s y i,hc',by simp [flip,ht]⟩
    exact .inl (by simpa only [flip,ht,if_false] using hc')
  have hb := he i ha hl
  have hg : (jInvariant ∘ u) i = flip s y i := by
    by_cases ht : i ∈ s
    · simpa only [flip,ht,if_true,inv_inv] using congrArg Inv.inv hb
    simpa only [flip,ht,if_false] using hb
  rwa [hg]

end
end ZilberPink.Legendre.RealCM.Boundary
