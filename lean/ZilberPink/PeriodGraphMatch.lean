import ZilberPink.PeriodGraphFull

/-!
# The algebraic closure of the common parametrization matches all periods
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open TopologicalSpace Function Set Filter
open scoped Topology
noncomputable section

variable {X T : Type} [TopologicalSpace X] [TopologicalSpace T]
  {n m r : ℕ} {M : ProjectiveModel X n} {N : ProjectiveModel T m}
  {Γ : Subgroup (RationalChange r)}

variable {U C : Type} [TopologicalSpace U] [TopologicalSpace C] [T2Space C]
  [IrreducibleSpace X] [IrreducibleSpace U] {k : ℕ} {L : ProjectiveModel U k}
  {f : U → X} {g : U → T} (hf : L.RegularInCharts M f) (hg : L.RegularInCharts N g)
  {p : M.Points → C} {q : N.Points → C} (hp : Continuous p) (hq : IsProperMap q)
  (he : ∀ u, q (N.point (g u)) = p (M.point (f u))) (hd : DenseRange f)
include hf hg hp hq he hd

theorem RegularInCharts.exists_full_match :
    ∃ R : Set (N.Product M), IsClosed R ∧ (∀ x, ∃ t, Product.mk t x ∈ R) ∧
      (∀ u ∈ R, q (N.point u.fst) = p (M.point u.snd)) := by
  let h := hg.segreMk hf
  let R := h.imageClosure (whole U)
  have he' : ∀ u ∈ (R : Set (N.Product M)), q (N.point u.fst) = p (M.point u.snd) := by
    intro v hv
    have ht : (N.segre M).point v ∈ (N.segre M).value ⁻¹' (R : Set (N.Product M)) := hv
    rw [h.imageClosure_classical] at ht
    have hcl := isClosed_eq (hq.continuous.comp (N.regular_fst M).onPoints.continuous)
      (hp.comp (N.regular_snd M).onPoints.continuous)
    refine closure_minimal ?_ hcl ht
    rintro _ ⟨_,⟨u,_,rfl⟩,rfl⟩
    exact he u
  refine ⟨R,R.isClosed,full_of_proper_match hp hq R.isClosed he' ?_,he'⟩
  refine (hf.denseRange_onPoints_of_dense hd).mono ?_
  rintro _ ⟨x,rfl⟩
  exact ⟨f (L.value x),⟨⟨g (L.value x),f (L.value x)⟩,subset_closure ⟨L.value x,mem_univ _,rfl⟩,rfl⟩,rfl⟩

end
end ZilberPink.Coordinates.ProjectiveModel
