import ZilberPink.PeriodExcessBound
import ZilberPink.PeriodSlicePlane
import ZilberPink.EqualPeriodBounds

/-!
# Every fiber meets a proper hyperplane from one countable family below maximal source rank
-/

namespace ZilberPink.Coordinates.Variation

open Function Set Filter
open scoped Topology
noncomputable section

variable {X T : Type} [TopologicalSpace X] [TopologicalSpace T]
  {n m r : ℕ} {M : ProjectiveModel X n} {N : ProjectiveModel T m}
  {Γ : Subgroup (RationalChange r)}

variable [IrreducibleSpace X] {V : Variation M r} {x z : X}

variable (V : Variation M r) (hs : M.Smooth) (z : X)
include hs

theorem period_fiber_infinite (hd : V.data.p (whole X) < sdim (whole X)) (x : X) :
    {y | V.chosenPeriodMap (z := z) le_rfl y = V.chosenPeriodMap (z := z) le_rfl x}.Infinite := by
  letI := M.t1
  let S := {y | V.chosenPeriodMap (z := z) le_rfl y = V.chosenPeriodMap (z := z) le_rfl x}
  intro hf
  have hS : IsClosed (S \ {x}) := (hf.subset (show S \ {x} ⊆ S from fun _ h => h.1)).isClosed
  have hu : M.Near x (fun t => t ∉ S \ {x}) := M.near_of_isOpen hS.isOpen_compl (by simp)
  have he := V.near_polarizedPeriod_eq_iff (le_refl (V.monodromyGroup z))
    (fun _ ⟨γ,hγ⟩ => hγ ▸ V.transportChange_isometry γ)
    (fun _ ⟨γ,hγ⟩ => hγ ▸ V.transportChange_integral γ) hs (V.covers x)
  obtain ⟨j,hj⟩ := Function.ne_iff.mp (M.nonzero x)
  have hl := V.subperiod_fiber_bound hs (Y := whole X) (mem_univ x) (l := 0) Fin.elim0 hj
    ((hu.and he).mono fun y h hy _ => by
      by_contra hn
      exact h.1 ⟨(V.hodgePeriodMap_eq_iff hs le_rfl y x).mp (Subtype.ext (h.2.mpr hy)),hn⟩)
  omega

theorem exists_period_plane (hd : V.data.p (whole X) < sdim (whole X)) (x : X) :
    ∃ j i u, M.testPlane j i u ≠ univ ∧ ∃ y ∈ M.testPlane j i u,
      V.chosenPeriodMap (z := z) le_rfl x = V.chosenPeriodMap (z := z) le_rfl y := by
  letI := M.t1
  let S := {y | V.chosenPeriodMap (z := z) le_rfl y = V.chosenPeriodMap (z := z) le_rfl x}
  have hc : IsClosed S := PeriodSymmetry.isClosed_coincident M.regular_id (M.regular_const M x)
    hs V hs le_rfl (V.monodromy_domainLevel hs z)
  have hn : ∃ Y ∈ inside S, (Y : Set X).Infinite := by
    by_contra! h
    exact V.period_fiber_infinite hs z hd x
      (M.ncard_le_components_of_finite_at hc Subset.rfl (fun _ _ Y hY _ => h Y hY)).1
  obtain ⟨Y,hY,hi⟩ := hn
  obtain ⟨y,hy⟩ := Y.isIrreducible.nonempty
  have hy' : ZilberPink.point y < Y :=
    lt_of_le_of_ne (singleton_subset_iff.mpr hy) (fun h => hi (h ▸ finite_singleton y))
  have hp : 0 < sdim Y := lt_of_le_of_lt (Int.natCast_nonneg _) (sdim_strictMono hs.1 hy')
  obtain ⟨j,i,u,hu,t,ht,hv⟩ := M.meets_testPlane Y hp
  exact ⟨j,i,u,hu,t,hv,(hY ht).symm⟩
end
end ZilberPink.Coordinates.Variation
