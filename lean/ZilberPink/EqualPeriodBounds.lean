import ZilberPink.EqualPeriodEquations
import ZilberPink.UFChartBounds
import ZilberPink.SPRegular
import ZilberPink.ComponentAction
import ZilberPink.Curve

/-!
# Uniform component counts and finite sections

For homogeneous tests of bounded degree in a fixed projective
model, the number of components is bounded. The same holds for
the number of points in a finite intersection on a component
away from all other components, when the intersecting equations
have bounded degree.
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open Set MvPolynomial TopologicalSpace

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n : ℕ} (M : ProjectiveModel X n)

theorem bound_degreeCut (b : ℕ) : ∃ N, ∀ S : Set X, M.DegreeCut b S →
    (maximalMembers (inside S)).Finite ∧ (maximalMembers (inside S)).ncard ≤ N := by
  classical
  letI := M.noetherian
  let U := fun j => {x | M.rep x j ≠ 0}
  choose B hB using fun j => M.bound_meeting (whole X) (M.isOpen_chartDomain j) (fun _ h => h) b
  refine ⟨∑ j, B j,fun S hS => ?_⟩
  have hc := hS.isClosed
  obtain ⟨F,hF,he⟩ := hS
  have hb (p) (hp : p ∈ F) : p.totalDegree ≤ b := by
    obtain ⟨d,hd,hh⟩ := hF p hp
    exact hh.totalDegree_le.trans hd
  have hh (j) : (meeting S (U j)).ncard ≤ B j := by
    refine hB j S hc (subset_univ _) F hb fun y _ hy => ?_
    have ht (p) (hp : p ∈ F) : eval (M.chart j y) p = 0 ↔ eval (M.rep y) p = 0 := by
      obtain ⟨d,_,hd⟩ := hF p hp
      have h : M.chart j y = (M.rep y j)⁻¹ • M.rep y := funext fun i => div_eq_inv_mul _ _
      rw [h,Chow.eval_smul_of_homogeneous hd,mul_eq_zero,or_iff_right (pow_ne_zero _ (inv_ne_zero hy))]
    rw [he]
    exact ⟨fun h p hp => (ht p hp).mpr (h p hp),fun h p hp => (ht p hp).mp (h p hp)⟩
  have hfin := finite_maximalMembers_inside hc
  refine ⟨hfin,?_⟩
  have hs : maximalMembers (inside S) ⊆ ⋃ j, meeting S (U j) := by
    intro Z hZ
    obtain ⟨x,hx⟩ := Z.isIrreducible.nonempty
    obtain ⟨j,hj⟩ : ∃ j, M.rep x j ≠ 0 := by
      by_contra! h
      exact M.nonzero x (funext h)
    exact mem_iUnion.mpr ⟨j,hZ,x,hx,hj⟩
  have hr (j) : (meeting S (U j)).Finite := hfin.subset (fun _ h => h.1)
  exact (ncard_le_ncard hs (finite_iUnion hr)).trans
    ((ncard_iUnion_le_of_fintype _).trans (Finset.sum_le_sum fun j _ => hh j))

include M in
omit [IrreducibleSpace X] in
theorem ncard_le_components_of_finite_at {S T : Set X} (hc : IsClosed S) (hT : T ⊆ S)
    (h : ∀ x ∈ T, ∀ Y ∈ inside S, x ∈ (Y : Set X) → (Y : Set X).Finite) :
    T.Finite ∧ T.ncard ≤ (maximalMembers (inside S)).ncard := by
  letI := M.noetherian
  letI := M.t1
  let q := ZilberPink.point (X := X)
  have hi : Function.Injective q := fun x y he => singleton_injective (congrArg (fun Z : Subvariety X => (Z : Set X)) he)
  have hm : q '' T ⊆ maximalMembers (inside S) := by
    rintro _ ⟨x,hx,rfl⟩
    refine ⟨singleton_subset_iff.mpr (hT hx),fun Y hY hlt => ?_⟩
    have hxy : x ∈ (Y : Set X) := hlt.le rfl
    have hf := h x hx Y hY hxy
    have hu : (Y : Set X) ⊆ {x} ∪ ((Y : Set X) \ {x}) := by
      intro y hy
      by_cases he : y = x
      · exact Or.inl he
      exact Or.inr ⟨hy,he⟩
    rcases isPreirreducible_iff_isClosed_union_isClosed.mp Y.isIrreducible.2 _ _
      isClosed_singleton (hf.subset diff_subset).isClosed hu with he|he
    · exact hlt.not_ge he
    exact (he hxy).2 rfl
  have hh := finite_maximalMembers_inside hc
  exact ⟨(hh.subset hm).of_finite_image hi.injOn, by rw [← ncard_image_of_injective T hi]; exact ncard_le_ncard hm hh⟩

theorem bound_sections_degreeCut (b c : ℕ) : ∃ N : ℕ, ∀ S L : Set X, M.DegreeCut b S → M.DegreeCut c L →
    ∀ Z ∈ maximalMembers (inside S), ((Z : Set X) ∩ L).Finite →
      {x ∈ (Z : Set X) ∩ L | ∀ Y ∈ maximalMembers (inside S), x ∈ (Y : Set X) → Y = Z}.ncard ≤ N := by
  letI := M.noetherian
  obtain ⟨N,hN⟩ := M.bound_degreeCut (max b c)
  refine ⟨N,fun S L hS hL Z hZ hfin => ?_⟩
  apply le_trans _ (hN _ (hS.inter hL)).2
  let T := {x ∈ (Z : Set X) ∩ L | ∀ Y ∈ maximalMembers (inside S), x ∈ (Y : Set X) → Y = Z}
  have hT : T ⊆ S ∩ L := fun _ h => ⟨hZ.1 h.1.1,h.1.2⟩
  refine (M.ncard_le_components_of_finite_at (hS.inter hL).isClosed hT ?_).2
  intro x hx Y hY hxy
  obtain ⟨W,hW,hle⟩ := exists_maximal_inside hS.isClosed (Z := Y) (fun _ h => (hY h).1)
  rw [hx.2 _ hW (hle hxy)] at hle
  exact hfin.subset (fun _ h => ⟨hle h,(hY h).2⟩)

end ZilberPink.Coordinates.ProjectiveModel
