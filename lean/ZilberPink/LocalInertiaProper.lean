import ZilberPink.LocalInertiaBoundary

/-!
# Proper period extension and finite local monodromy
-/

namespace ZilberPink.Coordinates.Variation

open Set Filter
open scoped Topology

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    {U : Set X} [IrreducibleSpace U] {ho : IsOpen U} (V : Variation (M.restrictOpen ho) r)
    (hs : (M.restrictOpen ho).Smooth) {z : U} {Γ : Subgroup (RationalChange r)}
    (hΓ : V.monodromyGroup z ≤ Γ) (hl : V.DomainLevel hs z Γ)

theorem finiteMonodromyAt_iff_torsion (hs : (M.restrictOpen ho).Smooth)
    (hb : M.CoordinateBoundary U) (x : X) : V.FiniteMonodromyAt x ↔ V.TorsionMonodromyAt x := by
  obtain ⟨z⟩ := (inferInstance : Nonempty U)
  have hl := V.monodromy_domainLevel hs z
  obtain ⟨E⟩ := V.exists_partialPeriodExtension hs le_rfl hl hb
  exact ⟨FiniteMonodromyAt.torsion,fun h => (E.mem_iff_finiteMonodromyAt hl hb x).mp (E.mem_of_torsionMonodromyAt hl hb h)⟩

include hs in
theorem finiteBoundaryCharts_iff_torsionLocalMonodromy (hb : M.CoordinateBoundary U) :
    V.FiniteBoundaryCharts ↔ V.TorsionLocalMonodromy := by
  refine ⟨fun h x _ => ?_,V.finiteBoundaryCharts_of_torsion hb⟩
  obtain ⟨z⟩ := (inferInstance : Nonempty U)
  have hl := V.monodromy_domainLevel hs z
  obtain ⟨E⟩ := V.exists_partialPeriodExtension hs le_rfl hl hb
  have he := (E.eq_univ_iff_finiteBoundaryCharts hl hb).mpr h
  exact ((E.mem_iff_finiteMonodromyAt hl hb x).mp (he.ge (mem_univ _))).torsion

include hs hl in
theorem compact_closure_iff_torsionLocalMonodromy (hk : M.ClassicallyCompact) (hb : M.CoordinateBoundary U) :
    IsCompact (closure (V.domainPeriodImage hΓ (V.hodgeDomain z) (whole U))) ↔ V.TorsionLocalMonodromy :=
  (V.compact_closure_iff_finiteBoundaryCharts hs hΓ hl hk hb).trans (V.finiteBoundaryCharts_iff_torsionLocalMonodromy hs hb)

include hl in
theorem exists_proper_extension_finiteMonodromy (ht : M.Smooth) (hk : M.ClassicallyCompact) (hb : M.CoordinateBoundary U) :
    ∃ E : V.PartialPeriodExtension hs hΓ, M.point ⁻¹' E.B = {x | V.FiniteMonodromyAt x} ∧
      IsOpen (M.point ⁻¹' E.B) ∧ IsProperMap (E.g ∘ (Subtype.val : E.B → M.Points)) ∧
      closure (V.domainPeriodImage hΓ (V.hodgeDomain z) (whole U)) = E.g '' E.B := by
  obtain ⟨E,hE⟩ := V.exists_proper_extension_of_crossing hs hΓ hl ht hk hb
  exact ⟨E,Set.ext (E.mem_iff_finiteMonodromyAt hl hb),hE⟩

end ZilberPink.Coordinates.Variation
