import ZilberPink.DomainRegular
import ZilberPink.PeriodSingular
import ZilberPink.CompactPeriodImage

/-!
# Period-image closure in a domain quotient

Compare the singularity tests after restricting the frames to a
domain. Closedness of its region and local saturation suffice.
No assumption of an algebraic model of the image is needed here.
-/

namespace ZilberPink.Coordinates.Variation

open Set Filter PolarizedQuotient
open scoped Topology

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X]
  {n r : ℕ} {M : ProjectiveModel X n} (V : Variation M r) {z : X}
  {Γ : Subgroup (RationalChange r)} (hΓ : V.monodromyGroup z ≤ Γ)
  (D : Set (polarizedFrames V.weight V.label (V.Q z)))

/-- Use the actual period values of the indicated subvariety. -/
def domainPeriodImage (Y : Subvariety X) : Set (DomainQuotient Γ D) :=
  Subtype.val ⁻¹' V.polarizedPeriodImage hΓ Y

/-- Closure and relative regularity are both taken inside the
domain quotient. The output remembers the underlying flag classes. -/
def domainSingular : Set (FlagQuotient V.label Γ) :=
  (forget Γ ∘ Subtype.val) '' {y ∈ closure (V.domainPeriodImage hΓ D (whole X)) |
    ¬ ∃ k, DomainQuotient.Regular (closure (V.domainPeriodImage hΓ D (whole X))) y k}

variable (hm : ∀ x : M.Points, V.polarizedPeriodMap hΓ x ∈ PolarizedQuotient.mk Γ '' D)

noncomputable def domainPeriodMap (x : M.Points) : DomainQuotient Γ D :=
  ⟨V.polarizedPeriodMap hΓ x, hm x⟩

theorem continuous_domainPeriodMap (hs : M.Smooth) : Continuous (V.domainPeriodMap hΓ D hm) :=
  (V.continuous_polarizedPeriodMap hΓ hs).subtype_mk _

theorem domainPeriodImage_eq_image (Y : Subvariety X) :
    V.domainPeriodImage hΓ D Y = V.domainPeriodMap hΓ D hm '' (M.value ⁻¹' (Y : Set X)) := by
  rw [domainPeriodImage, V.polarizedPeriodImage_eq_image]
  ext y
  exact ⟨fun ⟨t, ht, he⟩ => ⟨t, ht, Subtype.ext he⟩,
    fun ⟨t, ht, he⟩ => ⟨t, ht, congrArg Subtype.val he⟩⟩

include hm in
theorem domainPeriodImage_val (Y : Subvariety X) :
    Subtype.val '' V.domainPeriodImage hΓ D Y = V.polarizedPeriodImage hΓ Y := by
  rw [V.domainPeriodImage_eq_image hΓ D hm, V.polarizedPeriodImage_eq_image, image_image]
  rfl

include hm in
/-- There is equality of singular classes on the entire closure.
This compares the two relative holomorphic tests. -/
theorem domainSingular_eq (hQ : ∀ e ∈ Γ, ∀ v u, pairing (V.Q z) (e.l.mulVec v) (e.l.mulVec u) =
      pairing (V.Q z) v u) (hd : DomainQuotient.LocallySaturated Γ D) (hc : IsClosed (PolarizedQuotient.mk Γ '' D)) :
    V.domainSingular hΓ D = V.periodSingular hΓ := by
  let A := V.domainPeriodImage hΓ D (whole X)
  have hv : Subtype.val '' closure A = closure (V.polarizedPeriodImage hΓ (whole X)) :=
    (DomainQuotient.image_closure A hc).trans (congrArg closure (V.domainPeriodImage_val hΓ D hm _))
  have he (x : DomainQuotient Γ D) (k : ℕ) :
      DomainQuotient.Regular (closure A) x k ↔
        RegularQuotient (closure (V.polarizedPeriodImage hΓ (whole X))) x.val k := by
    rw [DomainQuotient.regular_iff x hQ hd, hv]
  apply Subset.antisymm
  · rintro _ ⟨x, ⟨hx, hn⟩, rfl⟩
    refine ⟨x.val, ⟨hv ▸ mem_image_of_mem Subtype.val hx, ?_⟩, rfl⟩
    rintro ⟨k, hk⟩
    exact hn ⟨k, (he x k).mpr hk⟩
  · rintro _ ⟨y, ⟨hy, hn⟩, rfl⟩
    obtain ⟨x, hx, rfl⟩ := hv.symm ▸ hy
    refine ⟨x, ⟨hx, ?_⟩, rfl⟩
    rintro ⟨k, hk⟩
    exact hn ⟨k, (he x k).mp hk⟩

end ZilberPink.Coordinates.Variation
