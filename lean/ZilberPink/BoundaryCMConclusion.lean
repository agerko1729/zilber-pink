import ZilberPink.BoundaryCMFiniteSlices

/-!
# Optimal finiteness when at most two boundary coordinates are free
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

theorem Narrow.finiteOptima (h : Narrow A C) (hc : C.Countable)
    (hd : (joint k).V.data.e Y ≤ 1) (hi : ∀ x ∈ (Y : Set (power k).X), js (origin.slot line k) x ∈ A) :
    (optima (joint k).V.data.e (inside (Y : Set (power k).X))).Finite := by
  obtain ⟨B,hB,hN⟩ := h.finite_set hc
  let D := B ∩ (jInvariant '' exceptional)
  have hf := hN.finite_off_slices hB.countable
  apply finite_of_small_support (R:=slab D k) (slab_closed (hB.subset inter_subset_left))
    (fun _ hx => slab_rank inter_subset_right hx) hd
  let P := standardParameters.power origin line k
  have he : Injective (values (origin.slot line k)) := by
    intro x y h'
    exact origin.power_ext line (Subsingleton.elim ..) (fun i => coord_injective (congrFun h' i))
  refine (hf.preimage he.injOn).subset fun x hx => ?_
  exact ⟨fun i => (P.point_zero_iff x).mp hx.2.1 (i,0),hi _ hx.1,hx.2.2⟩

end
end ZilberPink.Legendre.RealCM.Boundary
