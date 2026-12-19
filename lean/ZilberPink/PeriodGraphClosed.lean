import ZilberPink.PeriodGraphMatch

/-!
# Algebraicity on a proper companion descends across a dominant map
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

theorem RegularInCharts.isClosed_of_proper_match {A : Set X} {B : Set T}
    (ha : IsClosed (M.value ⁻¹' A)) (hb : IsClosed B)
    (hab : ∀ x t, q (N.point t) = p (M.point x) → (t ∈ B ↔ x ∈ A)) : IsClosed A := by
  obtain ⟨R,hR,hs,hr⟩ := hf.exists_full_match hg hp hq he hd
  have h : Product.snd '' (R ∩ Product.fst ⁻¹' B) = A := by
    apply Subset.antisymm
    · rintro _ ⟨u,⟨hu,hb⟩,rfl⟩
      exact (hab _ _ (hr u hu)).mp hb
    intro x hx
    obtain ⟨t,ht⟩ := hs x
    exact ⟨⟨t,x⟩,⟨ht,(hab _ _ (hr _ ht)).mpr hx⟩,rfl⟩
  rw [← h] at ha ⊢
  exact (N.regular_snd M).isClosed_image_of_classical (hR.inter (hb.preimage (N.regular_fst M).continuous)) ha

end
end ZilberPink.Coordinates.ProjectiveModel
