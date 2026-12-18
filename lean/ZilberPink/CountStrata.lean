import ZilberPink.ProjectiveConnected

/-!
# Algebraicity from constant-count strata

Suppose the upper level sets of an integer count are Zariski
closed. A classically closed locus whose membership is locally
constant on every level set is Zariski closed. Use the minimum
count on each irreducible closed set and Noetherian induction.
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open Filter Set TopologicalSpace
open scoped Topology

variable {X : Type} [TopologicalSpace X] {n : ℕ} (M : ProjectiveModel X n)
  {A : Set X} {f : X → ℕ}

theorem isClosed_of_count_strata (hf : ∀ k : ℕ, IsClosed {x | k ≤ f x})
    (ha : IsClosed (M.value ⁻¹' A)) (hl : ∀ x, M.Near x (fun y => f y = f x → (y ∈ A ↔ x ∈ A))) :
    IsClosed A := by
  classical
  letI := M.noetherian
  have wf : WellFounded ((· < ·) : Closeds X → Closeds X → Prop) := wellFounded_lt
  suffices ∀ Y : Closeds X, IsClosed ((Y : Set X) ∩ A) by
    simpa using this ⟨univ, isClosed_univ⟩
  intro Y
  induction Y using wf.induction with
  | h Y ih =>
    by_cases hir : IsIrreducible (Y : Set X)
    swap
    · obtain ⟨S, hs, hc, hi, he⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible Y.isClosed
      rw [he, sUnion_eq_biUnion, iUnion_inter]
      simp_rw [iUnion_inter]
      apply hs.isClosed_biUnion
      intro B hB
      have hle : B ⊆ (Y : Set X) := he.symm ▸ subset_sUnion_of_mem hB
      have hlt : B ⊂ (Y : Set X) := lt_of_le_of_ne hle fun h => hir (h ▸ hi B hB)
      exact ih ⟨B, hc B hB⟩ hlt
    let Z : Subvariety X := ⟨Y, hir, Y.isClosed⟩
    let k := sInf (f '' (Y : Set X))
    obtain ⟨x, hx, he⟩ : ∃ x ∈ (Y : Set X), f x = k := Nat.sInf_mem (hir.nonempty.image f)
    let D := {y | k + 1 ≤ f y}
    have hD : IsClosed D := hf _
    have hn : ¬ (Z : Set X) ⊆ D := by
      intro h
      have hle : k + 1 ≤ f x := h hx
      omega
    have hval (y) (hy : y ∈ (Z : Set X) \ D) : f y = k := by
      have hlo : k ≤ f y := Nat.sInf_le ⟨y, hy.1, rfl⟩
      have hhi : ¬ k + 1 ≤ f y := hy.2
      omega
    let U := M.value ⁻¹' ((Z : Set X) \ D)
    haveI : PreconnectedSpace U := Subtype.preconnectedSpace (M.isPreconnected_diff hD)
    have hloc : IsLocallyConstant (fun u : U => M.value u ∈ A) := by
      apply (IsLocallyConstant.iff_eventually_eq _).mpr
      intro u
      have h : ∀ᶠ v in 𝓝 u.val, f (M.value v) = f (M.value u) → (M.value v ∈ A ↔ M.value u ∈ A) :=
        (M.eventually_point_iff (M.value u) _).mpr (hl _)
      filter_upwards [(continuous_subtype_val.tendsto u).eventually h] with v hv
      exact propext (hv ((hval _ v.property).trans (hval _ u.property).symm))
    by_cases hs : ∃ u : U, M.value u ∈ A
    · obtain ⟨u, hu⟩ := hs
      have hU : U ⊆ M.value ⁻¹' A := fun v hv =>
        (hloc.apply_eq_of_preconnectedSpace ⟨v, hv⟩ u).mpr hu
      have hy := closure_minimal hU ha
      rw [show U = M.value ⁻¹' ((Z : Set X) \ D) from rfl, M.closure_diff hD hn] at hy
      have hY : (Y : Set X) ⊆ A := fun z hz => hy (show M.point z ∈ M.value ⁻¹' (Z : Set X) from hz)
      rw [inter_eq_left.mpr hY]
      exact Y.isClosed
    have hlt : (Y : Set X) ∩ D ⊂ (Y : Set X) :=
      lt_iff_le_not_ge.mpr ⟨inter_subset_left, fun h => hn (h.trans inter_subset_right)⟩
    have hsub : (Y : Set X) ∩ A ⊆ D := fun z hz =>
      by_contra fun h => hs ⟨⟨M.point z, hz.1, h⟩, hz.2⟩
    have hh : (Y : Set X) ∩ A = ((Y : Set X) ∩ D) ∩ A := by
      exact Subset.antisymm (fun z hz => ⟨⟨hz.1, hsub hz⟩, hz.2⟩) (inter_subset_inter_left A inter_subset_left)
    rw [hh]
    exact ih ⟨_, Y.isClosed.inter hD⟩ hlt

end ZilberPink.Coordinates.ProjectiveModel
