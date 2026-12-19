import ZilberPink.DominatingModel
import ZilberPink.AffineDensity
import ZilberPink.SpecialComponent
import ZilberPink.AffinePiece
import ZilberPink.AnalyticZeroSet
import ZilberPink.UFComponents

/-!
# Components meeting a given affine chart

A closed subset of a subvariety may have different equations
on different open sets. Each component meeting an open set
injects, via its chart prime, into the components of the
corresponding affine system.
-/

namespace ZilberPink

open Set Filter TopologicalSpace
open scoped Topology

variable {X : Type} [TopologicalSpace X]

theorem exists_component_isolation [NoetherianSpace X] {Z : Subvariety X}
    {H : Set X} (hH : IsClosed H) (hZ : Z ∈ maximalMembers (inside H)) :
    ∃ A : Set X, IsClosed A ∧ ¬ (Z : Set X) ⊆ A ∧ H ⊆ (Z : Set X) ∪ A := by
  classical
  obtain ⟨S, hS, hc, hir, he⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible hH
  let T := {W ∈ S | ¬ (Z : Set X) ⊆ W}
  have hT : T.Finite := hS.subset (fun _ h => h.1)
  let A := ⋃₀ T
  have hcl : ∀ W ∈ hT.toFinset, IsClosed W :=
    fun W hW => hc W (hT.mem_toFinset.mp hW).1
  refine ⟨A, ?_, ?_, ?_⟩
  · change IsClosed (⋃₀ T)
    rw [Set.sUnion_eq_biUnion]
    exact hT.isClosed_biUnion (fun W hW => hc W hW.1)
  · intro h
    have hu : (Z : Set X) ⊆ ⋃₀ (hT.toFinset : Set (Set X)) := by
      rw [hT.coe_toFinset]
      exact h
    obtain ⟨W, hW, hz⟩ := isIrreducible_iff_sUnion_isClosed.mp Z.isIrreducible hT.toFinset hcl hu
    exact (hT.mem_toFinset.mp hW).2 hz
  · intro x hx
    obtain ⟨W, hw, hxW⟩ := he ▸ hx
    by_cases h : (Z : Set X) ⊆ W
    · left
      let Y : Subvariety X := ⟨W, hir W hw, hc W hw⟩
      have hle : Z ≤ Y := h
      have hY : Y ∈ inside H := he.symm ▸ subset_sUnion_of_mem hw
      have heq := eq_of_le_of_not_lt hle (hZ.2 Y hY)
      exact heq.symm ▸ (show x ∈ (Y : Set X) from hxW)
    · exact .inr ⟨W, ⟨hw, h⟩, hxW⟩

namespace PrimeChart

open Coordinates

theorem locus_subset_of_eventually {n : ℕ} {Q : Spec n} {w : Vec n} (hw : w ∈ locus Q)
    {S : Set (Vec n)} (hS : AffineZeroSet S) (h : ∀ᶠ v in 𝓝 w, v ∈ locus Q → v ∈ S) :
    locus Q ⊆ S := by
  apply (locus_subset_zeroSet_iff hS).mpr
  intro p hp
  by_contra hn
  obtain ⟨t, ⟨ht, he⟩, h'⟩ := ((frequently_mem_locus_ne Q hw hn).and_eventually h).exists
  exact he (hp t (h' ht))

end PrimeChart

namespace Coordinates.ProjectiveModel

open PrimeChart

variable {n : ℕ} (M : ProjectiveModel X n) {H U : Set X} {Z Y : Subvariety X}
    {j : Fin n} {S : Set (Vec n)}

theorem chartPrime_component (hH : IsClosed H) (hY : H ⊆ (Y : Set X))
    (hU : IsOpen U) (hu : ∀ x ∈ U, M.rep x j ≠ 0) (hS : AffineZeroSet S)
    (he : ∀ x ∈ (Y : Set X), x ∈ U → (x ∈ H ↔ M.chart j x ∈ S))
    (hZ : Z ∈ maximalMembers (inside H)) (hne : ((Z : Set X) ∩ U).Nonempty)
    (hy : ∃ x ∈ (Y : Set X), M.rep x j ≠ 0) (hz : ∃ x ∈ (Z : Set X), M.rep x j ≠ 0) :
    M.chartPrime j Z hz ∈ components (PrimeChart.locus (M.chartPrime j Y hy) ∩ S) := by
  letI := M.noetherian
  obtain ⟨E, hE, hn, hcover⟩ := exists_component_isolation hH hZ
  obtain ⟨x, hx, hxu, hxe⟩ := Z.isIrreducible.2 U Eᶜ hU hE.isOpen_compl hne (not_subset.mp hn)
  have hj := hu x hxu
  let A := M.chartPrime j Z hz
  let B := M.chartPrime j Y hy
  have hx' : M.chart j x ∈ PrimeChart.locus A := M.affinePiece_subset j Z hz ⟨x, hx, hj, rfl⟩
  obtain ⟨V, hV, hsub⟩ := (M.near_of_isOpen (hU.inter hE.isOpen_compl) ⟨hxu, hxe⟩).in_chart hj
  have heq : ∀ᶠ v in 𝓝 (M.chart j x), v ∈ PrimeChart.locus A ↔ v ∈ PrimeChart.locus B ∩ S := by
    filter_upwards [M.eventually_affinePiece j Z hz hj, M.eventually_affinePiece j Y hy hj, hV] with v ha hb hv
    constructor
    · intro h
      obtain ⟨z, hzz, hjz, rfl⟩ := ha h
      have hm := hZ.1 hzz
      exact ⟨M.affinePiece_subset j Y hy ⟨z, hY hm, hjz, rfl⟩, (he z (hY hm) (hsub z hjz hv).1).mp hm⟩
    · rintro ⟨h, hs⟩
      obtain ⟨z, hzy, hjz, rfl⟩ := hb h
      obtain ⟨hzu, hze⟩ := hsub z hjz hv
      have hm := (he z hzy hzu).mpr hs
      exact M.affinePiece_subset j Z hz ⟨z, (hcover hm).resolve_right hze, hjz, rfl⟩
  have hT := (AffineZeroSet.locus B).inter hS
  refine (mem_components_iff hT).mpr ⟨locus_subset_of_eventually hx' hT (heq.mono fun _ h => h.mp), ?_⟩
  intro Q hQ hle
  apply locus_subset_iff.mp
  exact locus_subset_of_eventually (locus_subset_iff.mpr hle hx') (AffineZeroSet.locus A)
    (heq.mono fun _ h hv => h.mpr (hQ hv))

end Coordinates.ProjectiveModel
end ZilberPink
