import ZilberPink.InducedMatrix
import ZilberPink.AOStabilizer

/-!
# Finiteness of a trace orbit detected on a subgroup of finite index
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section


open Arithmetic

theorem finite_traceOrbit_iff_pull {G N H K : Type} [Group G] [Group N] [Group H]
    (α : G →* MulAut N) (χ : N → K) (φ : H →* G) (hi : φ.range.FiniteIndex) :
    (traceOrbit α χ).Finite ↔ (traceOrbit (α.comp φ) χ).Finite := by
  refine ⟨fun h => h.subset (by rintro _ ⟨g,rfl⟩; exact ⟨φ g,rfl⟩),fun h => ?_⟩
  letI := hi
  obtain ⟨F⟩ := exists_cosetFrames φ.range
  let T := fun i : Fin F.q => (fun t : N → K => t ∘ α (F.rep i)⁻¹) '' traceOrbit (α.comp φ) χ
  apply (finite_iUnion (fun i => show (T i).Finite from h.image _)).subset
  rintro t ⟨g,rfl⟩
  let i := F.perm g F.ref
  obtain ⟨a,ha⟩ := (F.entry g F.ref).property
  have he : φ a = g * F.rep i := by
    rw [ha]
    simpa only [F.identity,one_mul] using F.entry_spec g F.ref
  refine mem_iUnion.mpr ⟨i,_,mem_range_self a,funext fun v => ?_⟩
  change χ (α (φ a) (α (F.rep i)⁻¹ v)) = χ (α g v)
  have hh : α (φ a) * α (F.rep i)⁻¹ = α g := by rw [← map_mul,he,mul_inv_cancel_right]
  exact congrArg (fun j : MulAut N => χ (j v)) hh
end
end ZilberPink.Coordinates
