import ZilberPink.ComparisonFamilies
import ZilberPink.CurveCriterion
import ZilberPink.CurveReduction
import ZilberPink.SmoothImage

/-!
# Optimal subvarieties on a smooth curve

Apart from the whole base, the optima for the source defect are
exactly the numerical exceptions. Hence a comparison family for
the whole base suffices for both loci and every closed input.
-/

namespace ZilberPink.Coordinates.Variation

open Set

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
  {M : ProjectiveModel X n} (V : Variation M r) (hs : M.Smooth) (hd : sdim (whole X) ≤ 1)

include hs hd in
theorem optima_curve_eq_insert_numerical :
    optima V.data.e univ = insert (whole X) V.data.numerical := by
  letI := M.t1
  have hc := hs.2.analyticCover M.classicallyConnected
  apply Subset.antisymm
  · intro Z hz
    by_cases he : Z = whole X
    · exact Or.inl he
    obtain ⟨x, rfl⟩ := eq_point_of_lt_curve hs.1 hd he
    have hlt := lt_of_le_of_ne (le_whole (point x)) he
    have hdim := sdim_strictMono hs.1 hlt
    have h := hz.2 (whole X) (mem_univ _) hlt
    change V.data.a (point x) - sdim (point x) < V.data.a (whole X) - sdim (whole X) at h
    rw [V.domain_point x] at h
    exact Or.inr ((V.point_numerical_iff_curve hd hc x).mpr (by omega))
  · refine insert_subset ?_ (numerical_optimal_curve V hs hd (Or.inr hc))
    exact ⟨mem_univ _, fun Y _ h => (not_lt_of_ge (le_whole Y) h).elim⟩

include hs hd in
theorem conclusion_curve_iff_finite_optima {A : Set X} (hA : IsClosed A) :
    LocusConclusion V.data A ↔ (optima V.data.e univ).Finite := by
  have hc := hs.2.analyticCover M.classicallyConnected
  constructor
  · intro h
    letI := M.t1
    have hf := (V.conclusion_curve_iff hd hc hA).mp h
    rw [V.optima_curve_eq_insert_numerical hs hd]
    apply Set.Finite.insert
    apply (hf.image point).subset
    intro Z hz
    obtain ⟨x, he, hx⟩ := (V.numerical_curve_iff hd hc).mp hz
    exact ⟨x, hx, SetLike.coe_injective he.symm⟩
  · exact fun h => conclusion_curve_of_optima V hs hd (Or.inr hc) h A hA

include hs hd in
theorem imageConclusion_curve_iff_finite_optima (z : X) {A : Set X} (hA : IsClosed A) :
    V.ImageLocusConclusion z A ↔ (optima V.data.e univ).Finite :=
  (V.imageLocusConclusion_iff_smooth hs z A).trans (V.conclusion_curve_iff_finite_optima hs hd hA)

include hs hd in
/-- This uses one family and requires no closedness of transported loci. -/
theorem imageConclusion_curve_of_family (hf : Nonempty (ComparisonFamily V univ))
    (z : X) {A : Set X} (hA : IsClosed A) : V.ImageLocusConclusion z A := by
  obtain ⟨F⟩ := hf
  exact (V.imageLocusConclusion_iff_smooth hs z A).mpr
    (conclusion_curve_of_reduction V hs hd (Or.inr (hs.2.analyticCover M.classicallyConnected))
      (ComparisonFamily.ambient V isClosed_univ F) A hA)

end ZilberPink.Coordinates.Variation
