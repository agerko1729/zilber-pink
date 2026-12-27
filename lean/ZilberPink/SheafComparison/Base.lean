import ZilberPink.AffinePowerIso
import ZilberPink.BKUStatement
import ZilberPink.GOExtension
import ZilberPink.GOMonodromy
import ZilberPink.SPSliceComponents

/-!
# Changing the smooth coordinate base

A regular isomorphism identifies the subvarieties by direct image.
For the pullback variation the markings at corresponding points
are identical. The actual period images in the common domain agree,
including the germs used in the singularity test.
-/

namespace ZilberPink.Coordinates.ModelObj.RegularIso
open Set
noncomputable section
variable {A B : ModelObj} (F : RegularIso A B)

private def zariski : A.X ≃ₜ B.X := ⟨F.map, F.regular.continuous, F.inverse.continuous⟩

private theorem image_eq (Y : Subvariety A.X) :
    (F.regular.imageClosure Y : Set B.X) = F.map '' (Y : Set A.X) :=
  (F.zariski.isClosedMap _ Y.isClosed).closure_eq

private theorem inverse_image (Y : Subvariety A.X) :
    F.inverse.imageClosure (F.regular.imageClosure Y) = Y := by
  apply SetLike.coe_injective
  rw [show (F.inverse.imageClosure _ : Set A.X) = _ from F.symm.image_eq _, F.image_eq]
  simp only [symm, image_image, Equiv.symm_apply_apply, image_id']

/-- Send a member to its image in the new coordinates. -/
def var : Subvariety A.X ≃o Subvariety B.X where
  toFun := F.regular.imageClosure
  invFun := F.inverse.imageClosure
  left_inv := F.inverse_image
  right_inv := F.symm.inverse_image
  map_rel_iff' := by
    intro Y Z
    change (F.regular.imageClosure Y : Set B.X) ⊆ F.regular.imageClosure Z ↔ (Y : Set A.X) ⊆ Z
    rw [F.image_eq, F.image_eq]
    exact image_subset_image_iff F.map.injective

theorem var_image (Y : Subvariety A.X) : (F.var Y : Set B.X) = F.map '' (Y : Set A.X) :=
  F.image_eq Y

theorem var_whole : F.var (whole A.X) = whole B.X :=
  F.regular.imageClosure_whole F.map.surjective.denseRange

variable {r : ℕ} (V : Variation B.M r)
local notation "W" => Variation.pullback V F.regular

theorem monodromyGroup_eq (z : A.X) : (W).monodromyGroup z = V.monodromyGroup (F.map z) :=
  V.pullback_monodromyGroup_eq F.regular B.smooth (F.map.surjective.range_eq ▸ isOpen_univ) F.points.isEmbedding z

theorem integralGenericGroup_eq (z : A.X) :
    (W).integralGenericGroup A.smooth z = V.integralGenericGroup B.smooth (F.map z) := by
  ext e
  simp only [Variation.mem_integralGenericGroup,
    V.pullback_genericGroup F.regular B.smooth A.smooth F.map.surjective.denseRange z]

theorem integralIdentityGroup_eq (z : A.X) :
    (W).integralIdentityGroup A.smooth z = V.integralIdentityGroup B.smooth (F.map z) := by
  ext e
  change e.integral ∧ e.l ∈ realIdentityGroup ((W).genericGroup z) ↔
    e.integral ∧ e.l ∈ realIdentityGroup (V.genericGroup (F.map z))
  rw [V.pullback_genericGroup F.regular B.smooth A.smooth F.map.surjective.denseRange z]

theorem hodgeDomain_eq (z : A.X) : (W).hodgeDomain z = V.hodgeDomain (F.map z) :=
  V.pullback_hodgeDomain F.regular B.smooth A.smooth F.map.surjective.denseRange z

variable {z : A.X} {Γ : Subgroup (RationalChange r)}
    (hg : V.monodromyGroup (F.map z) ≤ Γ)
local notation "hg'" => le_trans (Variation.pullback_monodromyGroup_le V F.regular z) hg

theorem proper_iff :
    IsProperMap ((W).hodgePeriodMap hg' A.smooth) ↔ IsProperMap (V.hodgePeriodMap hg B.smooth) := by
  have h (D : Set (polarizedFrames V.weight V.label (V.Q (F.map z))))
      (hm : ∀ x, (W).polarizedPeriodMap hg' x ∈ PolarizedQuotient.mk Γ '' D)
      (he : D = V.hodgeDomain (F.map z)) :
      IsProperMap ((W).domainPeriodMap hg' D hm) ↔ IsProperMap (V.hodgePeriodMap hg B.smooth) := by
    subst D
    have hd : (W).domainPeriodMap hg' _ hm = V.hodgePeriodMap hg B.smooth ∘ F.points :=
      funext fun x => Subtype.ext (V.pullback_polarizedPeriodMap F.regular hg hg' x)
    rw [hd]
    constructor
    · intro hp
      simpa only [Function.comp_def, Homeomorph.apply_symm_apply] using hp.comp F.points.symm.isProperMap
    · exact fun hp => hp.comp F.points.isProperMap
  exact h _ _ (F.hodgeDomain_eq V z)

theorem period_image (Y : Subvariety A.X) :
    (W).domainPeriodImage hg' (V.hodgeDomain (F.map z)) Y =
      V.domainPeriodImage hg (V.hodgeDomain (F.map z)) (F.var Y) := by
  have he : (W).chosenPeriodMap hg' '' (Y : Set A.X) = V.chosenPeriodMap hg '' (F.var Y : Set B.X) := by
    rw [F.var_image, image_image, funext (V.pullback_chosenPeriodMap F.regular hg hg')]
    rfl
  exact congrArg (fun S => Subtype.val ⁻¹' (PolarizedQuotient.forget Γ ⁻¹' S)) he

private theorem orbit_test {T : ModelObj} (U : Variation T.M r) (Y : Subvariety T.X) (d : ℕ) :
    (∃ x, U.GenericByPaths Y x ∧ U.RegularOrbit x d) ↔ d = (U.data.a Y).toNat := by
  obtain ⟨x, hx⟩ := U.exists_genericByPaths_smooth (Z := Y) T.smooth
  exact ⟨fun ⟨_, h, hd⟩ => (U.regularOrbit_iff T.smooth h d).mp hd,
    fun hd => ⟨x, hx, (U.regularOrbit_iff T.smooth hx d).mpr hd⟩⟩

theorem dimensions_iff (Y : Subvariety A.X) (a p : ℕ) :
    BKU.Dimensions (W) hg' Y a p ↔ BKU.Dimensions V hg (F.var Y) a p := by
  unfold BKU.Dimensions
  rw [orbit_test (T := A), orbit_test (T := B), (V.pullback_ranks F.regular B.smooth Y).2,
    F.hodgeDomain_eq V z, F.period_image V hg Y]
  rfl

private theorem special_iff (Y : Subvariety A.X) : Y ∈ (W).pathSpecial ↔ F.var Y ∈ V.pathSpecial := by
  rw [(W).pathSpecial_eq_smooth A.smooth, V.pathSpecial_eq_smooth B.smooth]
  have ht (Z : Subvariety A.X) : (W).data.g Z = V.data.g (F.var Z) :=
    (V.pullback_ranks F.regular B.smooth Z).1
  constructor
  · intro h Z hl
    obtain ⟨T, rfl⟩ := F.var.surjective Z
    rw [← ht, ← ht]
    exact h T (F.var.lt_iff_lt.mp hl)
  · intro h Z hl
    rw [ht, ht]
    exact h _ (F.var.lt_iff_lt.mpr hl)

/-- Both clauses are unchanged at any common level containing
monodromy. Neither properness nor neatness enters this equivalence. -/
theorem atypical_iff (Y : Subvariety A.X) : Y ∈ BKU.atypical (W) hg' ↔ F.var Y ∈ BKU.atypical V hg := by
  simp only [BKU.atypical, mem_setOf_eq, F.special_iff V, F.dimensions_iff V hg, F.var_whole]
  rw [F.hodgeDomain_eq V z, F.period_image V hg Y, F.period_image V hg (whole A.X), F.var_whole]
  rfl

theorem atypical_eq : F.var '' BKU.atypical (W) hg' = BKU.atypical V hg := by
  ext Z
  obtain ⟨Y, rfl⟩ := F.var.surjective Z
  rw [F.var.injective.mem_set_image, F.atypical_iff V hg Y]

theorem maximal_atypical_eq :
    F.var '' maximalMembers (BKU.atypical (W) hg') = maximalMembers (BKU.atypical V hg) := by
  rw [← F.atypical_eq V hg]
  exact (maximalMembers_image F.var.toOrderEmbedding _).symm

end
end ZilberPink.Coordinates.ModelObj.RegularIso
