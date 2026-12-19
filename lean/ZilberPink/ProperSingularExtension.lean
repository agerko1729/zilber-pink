import ZilberPink.PeriodCompanionPull
import ZilberPink.PeriodDomainCrossing
import ZilberPink.ProperSingularGeometry
import ZilberPink.ExactPresentations
import ZilberPink.GOMonodromy

/-!
# The same level controls all the periods on the finite-monodromy locus
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

variable {X T : Type} [TopologicalSpace X] [TopologicalSpace T]
  {n m r : ℕ} {M : ProjectiveModel X n} {N : ProjectiveModel T m}
  {Γ : Subgroup (RationalChange r)}

variable [IrreducibleSpace X] {U : Set X} [IrreducibleSpace U] {ho : IsOpen U}

theorem Variation.geometry_and_companion_of_extension (V : Variation (M.restrictOpen ho) r)
    (hs : M.Smooth) (hk : M.ClassicallyCompact) (ht : M.CoordinateBoundary U)
    (hp : ProperSingularGeometry)
    {z : U} (hΓ : V.monodromyGroup z ≤ Γ)
    (hl : V.DomainLevel (M.smooth_restrictOpen ho hs) z Γ)
    (hfree : ∀ e ∈ V.monodromyGroup z, IsOfFinOrder e → e = 1) :
    V.DomainGeometry hΓ ∧ V.HasPeriodCompanion hΓ := by
  let B := {x | V.FiniteMonodromyAt x}
  obtain ⟨hb,hu,hi,W,he,hp'⟩ := V.exists_proper_variation_extension hs hk ht z hfree
  letI : IrreducibleSpace B := hi
  let hf := M.regular_inclusionOpen ho hb hu
  have hi' : IsOpen (range (Set.inclusion hu)) := by
    have h : range (Set.inclusion hu) = Subtype.val ⁻¹' U := by
      ext x
      exact ⟨fun ⟨y,hy⟩ => hy ▸ y.2,fun hx => ⟨⟨x.1,hx⟩,rfl⟩⟩
    rw [h]
    exact ho.preimage continuous_subtype_val
  have hd := hf.denseRange_onPoints hi'
  have hi'' : Topology.IsEmbedding hf.onPoints :=
    (show (M.restrictOpen ho).SameCoordinates (M.restrictOpen hb) (Set.inclusion hu) from
      fun t => ⟨1,one_ne_zero,(one_smul ℂ _).symm⟩).isEmbedding_points
  have H : (W.pullback hf).monodromyGroup z ≤ Γ := by rwa [he]
  have hb' := M.smooth_restrictOpen hb hs
  have ho' := M.smooth_restrictOpen ho hs
  have G := (W.pullback_monodromyGroup_eq hf hb' hi' hi'' z) ▸ H
  have L := (W.pullback_domainLevel_iff hf hb' ho' (hf.denseRange_of_points hd) z Γ).mp
    (by rwa [he])
  have hc := V.exactCrossing_finiteMonodromy ho' hΓ hl ht
  have R := hp.applies W hb' (hc.hasExactCrossingCover hb hs hk) G L (hp' _ Γ G L)
  have h := W.pullback_domainGeometry hf hb' ho' G H hd R
  have h' := W.proper_pullback_companion hf hb' ho' (hf.denseRange_of_points hd) G H (hp' _ Γ G L) R
  constructor
  · simpa only [he] using h
  simpa only [he] using h'

theorem Variation.domainGeometry_of_free_extension (V : Variation (M.restrictOpen ho) r)
    (hs : M.Smooth) (hk : M.ClassicallyCompact) (ht : M.CoordinateBoundary U)
    (hp : ProperSingularGeometry)
    {z : U} (hΓ : V.monodromyGroup z ≤ Γ)
    (hl : V.DomainLevel (M.smooth_restrictOpen ho hs) z Γ)
    (hfree : ∀ e ∈ V.monodromyGroup z, IsOfFinOrder e → e = 1) :
    V.DomainGeometry hΓ :=
  (V.geometry_and_companion_of_extension hs hk ht hp hΓ hl hfree).1

end
end ZilberPink.Coordinates
