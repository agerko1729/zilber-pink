import ZilberPink.PeriodSliceFibers
import ZilberPink.PeriodRationalGeneric

/-!
# A dominant correspondence with a lower-dimensional period slice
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

theorem exists_lower_correspondence (hd : V.data.p (whole X) < sdim (whole X)) :
    ∃ Y : Subvariety (M.Product M), (M.regular_fst M).imageClosure Y = whole X ∧
      (M.regular_snd M).imageClosure Y < whole X ∧
      ∀ t ∈ (Y : Set (M.Product M)), V.chosenPeriodMap (z := z) le_rfl t.fst = V.chosenPeriodMap (z := z) le_rfl t.snd := by
  letI := M.locallyCompactSpace_points
  letI := (M.segre M).noetherian
  letI := (M.segre M).t1
  let P := V.chosenPeriodMap (z := z) le_rfl
  let H := fun t : Fin n × Fin n × ℕ => M.testPlane t.1 t.2.1 t.2.2
  let I := {t // H t ≠ univ}
  let R := fun t : I => {v : M.Product M | P v.fst = P v.snd ∧ v.snd ∈ H t}
  have hR (t : I) : IsClosed (R t) := (V.isClosed_period_relation hs le_rfl (V.monodromy_domainLevel hs z)).inter
    ((M.isClosed_testPlane ..).preimage (M.regular_snd M).continuous)
  let J := fun t => maximalMembers (inside (R t))
  letI (t : I) : Finite (J t) := (finite_maximalMembers_inside (hR t)).to_subtype
  let K := Σ t : I, ↥(J t)
  let F := fun t : K => ((M.regular_fst M).imageClosure t.2.val : Set X)
  have he : ∃ t, F t = univ := by
    by_contra! h
    obtain ⟨x,_,hx⟩ := M.exists_avoiding_countable (whole X) (countable_range F) (by
      rintro _ ⟨t,rfl⟩
      exact ⟨((M.regular_fst M).imageClosure _).isClosed,fun h' => h t (eq_univ_of_univ_subset h')⟩)
    obtain ⟨j,i,u,hn,y,hy,he⟩ := V.exists_period_plane hs z hd x
    let t : I := ⟨(j,i,u),hn⟩
    let a : M.Product M := ⟨x,y⟩
    have ha : a ∈ R t := ⟨he,hy⟩
    obtain ⟨Y,hY,hle⟩ := exists_maximal_inside (hR t) (Z := ZilberPink.point a) (singleton_subset_iff.mpr ha)
    let v : K := ⟨t,Y,hY⟩
    exact hx (mem_sUnion_of_mem (show x ∈ F v from subset_closure ⟨a,hle rfl,rfl⟩) (mem_range_self v))
  obtain ⟨⟨t,Y,hY⟩,he⟩ := he
  refine ⟨Y,SetLike.coe_injective he,?_,fun a ha => (hY.1 ha).1⟩
  have h : ((M.regular_snd M).imageClosure Y : Set X) ⊆ H t :=
    closure_minimal (image_subset_iff.mpr fun _ ha => (hY.1 ha).2) (M.isClosed_testPlane ..)
  refine lt_of_le_of_ne (le_whole _) (fun e => ?_)
  rw [e] at h
  exact t.property (eq_univ_of_univ_subset h)
end
end ZilberPink.Coordinates.Variation
