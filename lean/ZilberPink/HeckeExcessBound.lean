import ZilberPink.HeckeExcessClosure
import ZilberPink.HeckeExcessDense
import ZilberPink.HeckeExcessTrack
import ZilberPink.CodimensionTestModular

/-!
# Non-density of strongly special subsets on a nonspecial Legendre input
-/

namespace ZilberPink.Legendre.HeckeExcess

open Set Function Coordinates ModelObj DisjointCusp TriangleCusp AffineLine Factors
noncomputable section
variable {k l : ℕ} {Y Z : Subvariety (power k).X}

theorem nonneg (Y : Subvariety (power k).X) : 0 ≤ (joint k).V.data.e Y := by
  rw [Variation.source_defect_sdim]
  exact sub_nonneg.mpr (dimension_ordinary Y)

theorem special_iff (Y : Subvariety (power k).X) : Y ∈ (joint k).V.data.special ↔ (joint k).V.data.e Y = 0 := by
  rw [standard_power_special_iff_dimension,origin_dimension,zero_add,Variation.source_defect_sdim,sub_eq_zero]
  exact eq_comm

def members (Y : Subvariety (power k).X) := {Z | Z ≤ Y ∧ Varying Z ∧ (joint k).V.data.e Z = 0}

theorem full_bound (hy : (joint k).V.data.a Y = k) (hd : 0 < (joint k).V.data.e Y) :
    ∃ D : Set (power k).X, IsClosed D ∧ ¬ (Y : Set (power k).X) ⊆ D ∧
      ∀ Z ∈ members Y, (Z : Set (power k).X) ⊆ D := by
  have ht : 0 ≤ sdim Y := Int.natCast_nonneg _
  rw [Variation.source_defect_sdim,hy] at hd
  letI : NeZero k := ⟨by omega⟩
  obtain ⟨p,hp,he⟩ := exists_j_relation (origin.slot_regular line k) (Y:=Y) (show sdim Y < k by omega)
  obtain ⟨D,hD,hn,hw⟩ := outputs_bound (admissible_graphs hp) hy
  obtain ⟨x,hx,hg⟩ := exists_test_orbit p
  refine ⟨D,hD,hn,fun Z hz => subset_of_matches hx hz.2.1 hz.2.2 hD (fun z ht hm => ?_)⟩
  obtain ⟨G,hG,hu⟩ := hg (parameters z) (fun _ => coord_notMem _) hm (he z (hz.1 ht))
  have hh : Seed.out (Seed.put G) = z := by
    apply parameters_injective
    unfold parameters
    rw [Seed.out_read,Seed.read_put]
    exact funext hu
  rw [←hh]
  exact hw G hG

theorem Varying.projection (h : Varying Z) (r : Fin l → Fin k) :
    Varying ((projection_regular r).imageClosure Z) := by
  intro i c he
  apply h (r i) c
  intro x hx
  have ht : parameters (DisjointCusp.projection r x) i = c := he (subset_closure ⟨x,hx,rfl⟩)
  simpa only [parameters,projection_values,comp_apply,mem_setOf_eq] using ht

theorem general_bound (hd : 0 < (joint k).V.data.e Y) :
    ∃ D : Set (power k).X, IsClosed D ∧ ¬ (Y : Set (power k).X) ⊆ D ∧
      ∀ Z ∈ members Y, (Z : Set (power k).X) ⊆ D := by
  obtain ⟨l,_,e,ha,hr,h⟩ := HeckeDivisor.independent_projection Y
  let f := projection_regular e
  have ht : 0 < (joint l).V.data.e (f.imageClosure Y) := by
    rw [Variation.source_defect_sdim,hr,(h Y le_rfl).1,←ha,←Variation.source_defect_sdim]
    exact hd
  obtain ⟨D,hD,hn,hz⟩ := full_bound hr ht
  have hp : ¬ (Y : Set (power k).X) ⊆ projection e ⁻¹' D := fun hh => hn (closure_minimal (image_subset_iff.mpr hh) hD)
  refine ⟨_,hD.preimage f.continuous,hp,fun Z hs x hx => ?_⟩
  have hm : f.imageClosure Z ∈ members (f.imageClosure Y) :=
    ⟨closure_mono (image_mono hs.1),hs.2.1.projection e,le_antisymm ((h Z hs.1).2.trans_eq hs.2.2) (nonneg _)⟩
  exact hz _ hm (subset_closure ⟨x,hx,rfl⟩)

end
end ZilberPink.Legendre.HeckeExcess
