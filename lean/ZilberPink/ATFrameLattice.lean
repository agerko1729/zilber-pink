import ZilberPink.ATBasis

/-!
# The invariant lattice in moving coordinates

Take the inverse image of the integral span of the
geometric matrices. Clearing denominators proves
that it spans. It need not be the initial lattice.
-/

namespace ZilberPink.Arithmetic.TraceData.TangentFrame

open Set

variable {K Γ A U : Type*} [Field K] [Group Γ] {N : Subgroup Γ} [N.Normal]
    [Ring A] [Algebra K A] {D : TraceData K N A} [AddCommGroup U] [Module K U] (E : D.TangentFrame U)
    (R : Type*) [CommRing R] [Algebra R K] [IsFractionRing R K] [IsNoetherianRing R]
    [Module R A] [IsScalarTower R K A] [Module R U] [IsScalarTower R K U]

theorem invariant_lattice (B : Submodule R A) (hB : B.FG) (hb : ∀ n, D.ρ n ∈ B) :
    ∃ M : Submodule R U, M.FG ∧ Submodule.span K (M : Set U) = ⊤ ∧
      ∀ g x, x ∈ M → E.extension g x ∈ M := by
  let S := Submodule.span R (range D.ρ)
  let M := S.comap (E.embed.restrictScalars R)
  have hS : S ≤ B := Submodule.span_le.mpr (range_subset_iff.mpr hb)
  have he : M ≤ B.map (E.back.restrictScalars R) := fun x hx => ⟨E.embed x, hS hx, E.left x⟩
  refine ⟨M, (hB.map _).of_le he, top_unique ?_, ?_⟩
  · intro x _
    obtain ⟨t, ht⟩ := multiple_mem_span_of_mem_localization_span
      (nonZeroDivisors R) K _ _ (D.mem_span (E.embed x))
    have hm : (algebraMap R K (t : R)) • x ∈ M := by
      change E.embed ((algebraMap R K (t : R)) • x) ∈ S
      rw [map_smul, IsScalarTower.algebraMap_smul]
      exact ht
    exact ((Submodule.span K (M : Set U)).smul_mem_iff (IsLocalization.map_units K t).ne_zero).mp
      (Submodule.subset_span hm)
  · intro g x hx
    change E.embed (E.extension g x) ∈ S
    rw [E.embed_extension]
    exact D.integral_span_stable R g hx

end ZilberPink.Arithmetic.TraceData.TangentFrame
