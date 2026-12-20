import ZilberPink.IsolationTransferExceptional
import ZilberPink.IsolationTransferOne

/-!
# Exact exceptional configurations of transcendence degree at most one
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

open Energy.Characters AffineLine TubeModel

open Fuchsian.Infinitesimal.Equations Fuchsian.Infinitesimal.Equations.Filtered.Exceptional
open LowerDimension
namespace TubeModel

variable {k n l q d : ℕ} {P : Finset ℂ} {w : ℂ} (D : Envelope P w)

open PathCover Fuchsian Fuchsian.Infinitesimal Equations.Filtered

theorem entries_of_exceptionalTuple {u : Vec k} (hu : u ∈ exceptionalTuples 1 k) (i : Fin k) :
    u i ∈ RigidData.allEntries := by
  simp only [exceptionalTuples,mem_iUnion] at hu
  obtain ⟨n,j,s,t,ht,rfl⟩ := hu
  exact allEntries_of_low ht (Nat.lt_succ_iff.mp j.isLt) (s i)

theorem AlwaysExceptional.entries (h : AlwaysExceptional P) (hr : RankBound P 1) :
    (P : Set ℂ) ⊆ RigidData.allEntries :=
  fun z hz => entries_of_exceptionalTuple (h.of_rank hr (fun _ : Fin 1 => z) (fun _ => hz)) 0

theorem AlwaysExceptional.exists_transcendental (h : AlwaysExceptional P) :
    ∃ z ∈ P, ¬ IsAlgebraic ℚ z := by
  by_contra! ha
  exact not_exceptional_of_rank_zero (fun a hu he => (he.transcendental 0) (ha _ (hu 0))) h

theorem exceptional_iff_entry (hr : RankBound P 1) :
    AlwaysExceptional P ↔ ∃ z ∈ P, z ∈ RigidData.allEntries ∧ ¬ IsAlgebraic ℚ z := by
  constructor
  · intro h
    obtain ⟨z,hz,hn⟩ := h.exists_transcendental
    exact ⟨z,hz,h.entries hr hz,hn⟩
  rintro ⟨z,hz,hi,hn⟩
  exact exceptional_of_entry hz hi hn

theorem singleton_rank (v : ℂ) : RankBound {v} 1 := by
  intro a ha h
  have he := h.injective ((Finset.mem_singleton.mp (ha 0)).trans (Finset.mem_singleton.mp (ha 1)).symm)
  exact (by decide : (0 : Fin 2) ≠ 1) he

theorem exceptional_singleton (v : ℂ) :
    AlwaysExceptional {v} ↔ v ∈ RigidData.allEntries ∧ ¬ IsAlgebraic ℚ v := by
  rw [exceptional_iff_entry (singleton_rank v)]
  simp

/-- The predicate on singleton puncture sets tests deficient auxiliary
coordinates in all ranks and all configurations. -/
theorem isolatedPoles_iff_singletons :
    AlgebraicIsolatedPoles ↔ ∀ v : ℂ, ¬ AlwaysExceptional {v} := by
  refine ⟨fun h v he => ?_,AlgebraicIsolatedPoles_of_singletons⟩
  obtain ⟨hi,hn⟩ := (exceptional_singleton v).mp he
  exact hn (RigidData.allEntries_iff_poles.mpr h v hi)

theorem isolatedPoles_iff_rank_one :
    AlgebraicIsolatedPoles ↔ ∀ P, RankBound P 1 → ¬ AlwaysExceptional P := by
  refine ⟨fun h P hr he => ?_,fun h => isolatedPoles_iff_singletons.mpr (fun v => h _ (singleton_rank v))⟩
  obtain ⟨v,_,hi,hn⟩ := (exceptional_iff_entry hr).mp he
  exact hn (RigidData.allEntries_iff_poles.mpr h v hi)


end TubeModel
end
end ZilberPink.Coordinates
