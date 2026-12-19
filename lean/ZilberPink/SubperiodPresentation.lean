import ZilberPink.SubperiodPatch
import ZilberPink.PeriodReachPresentation
import ZilberPink.SmoothPiece

/-!
# Pure-dimensional analytic germs over irreducible subvarieties
-/

namespace ZilberPink.Coordinates.Variation

open Function Set Filter
open scoped Topology
noncomputable section

variable {X T : Type} [TopologicalSpace X] [TopologicalSpace T]
  {n m r : ℕ} {M : ProjectiveModel X n} {N : ProjectiveModel T m}
  {Γ : Subgroup (RationalChange r)}

variable [IrreducibleSpace X] {V : Variation M r} {x z : X}

open ArcResolution DomainQuotient ComplexGerms
variable (V : Variation M r) (hs : M.Smooth) (hΓ : V.monodromyGroup z ≤ Γ)
  (hl : V.DomainLevel hs z Γ)
  {b : DomainQuotient Γ (V.hodgeDomain z)} {d k : ℕ}

include hl

variable [IrreducibleSpace T] {f : T → X} (hf : N.RegularInCharts M f)

omit hl in
theorem subperiod_closure_eq :
    closure (range (V.chartPeriod hs hΓ ∘ f)) =
      closure (V.domainPeriodImage hΓ (V.hodgeDomain z) (hf.imageClosure (whole T))) := by
  let p := V.hodgePeriodMap hΓ hs
  have he : range (V.chartPeriod hs hΓ ∘ f) = p '' (M.point '' (f '' (whole T : Set T))) := by
    rw [← image_comp,← image_comp]
    exact image_univ.symm
  rw [he,V.hodgePeriodImage_eq hΓ hs,hf.imageClosure_classical]
  refine Subset.antisymm (closure_mono (image_mono subset_closure)) (closure_minimal ?_ isClosed_closure)
  rintro _ ⟨x,hx,rfl⟩
  exact map_mem_closure (V.continuous_hodgePeriodMap hΓ hs) hx (fun _ h => mem_image_of_mem p h)

theorem embedded_subperiod (Y : Subvariety X) (L : EmbeddingChart b k) :
    Nonempty (CompactImagePresentation (L.coord '' (closure (V.domainPeriodImage hΓ (V.hodgeDomain z) Y) ∩ L.region))
      (L.coord b) (V.data.p Y).toNat) := by
  let A : ModelObj := ⟨X,n,M,hs⟩
  obtain ⟨S⟩ := A.exists_smoothPiece Y
  have he : S.regular.imageClosure (whole S.B.X) = Y := by
    apply SetLike.coe_injective
    change closure (S.val '' univ) = _
    rw [image_univ,S.closure_range]
  rw [← he,← V.subperiod_closure_eq hs hΓ S.regular]
  apply ImagePatch.pure_of_lifts L.image_closure_sub _
    (fun _ => V.subperiod_patch_of_ultra hs hΓ hl S.regular S.B.smooth L)
  rintro _ ⟨_,⟨⟨y,rfl⟩,h⟩,rfl⟩
  obtain ⟨P,hp,hm,hy⟩ := V.full_subperiod_patch hs hΓ hl S.regular S.B.smooth L (y := y) h
  exact ⟨P,hp,hm.trans subset_closure,hy.self⟩
end
end ZilberPink.Coordinates.Variation
