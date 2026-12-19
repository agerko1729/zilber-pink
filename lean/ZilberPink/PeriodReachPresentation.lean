import ZilberPink.PeriodReachPatch

/-!
# Pure-dimensional analytic germs of the entire period image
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

theorem embedded_periodClosure (L : EmbeddingChart b k) :
    Nonempty (CompactImagePresentation (L.coord '' (closure (V.domainPeriodImage hΓ (V.hodgeDomain z) (whole X)) ∩ L.region))
      (L.coord b) (V.data.p (whole X)).toNat) := by
  rw [V.domainPeriodImage_whole_eq_range hs hΓ]
  apply ImagePatch.pure_of_lifts L.image_closure_sub _ (fun _ => V.period_patch_of_ultra hs hΓ hl L)
  rintro _ ⟨_,⟨⟨y,rfl⟩,h⟩,rfl⟩
  obtain ⟨P,hp,hm,hy⟩ := V.full_patch_of_attained hs hΓ hl L (y := M.value y) h
  exact ⟨P,hp,hm.trans subset_closure,hy.self⟩
end
end ZilberPink.Coordinates.Variation
