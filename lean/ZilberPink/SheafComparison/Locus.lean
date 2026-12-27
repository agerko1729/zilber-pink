import ZilberPink.SheafComparison.Transport
import ZilberPink.SheafComparison.Identification
import ZilberPink.RemarkingDomain
import ZilberPink.HodgeIdentification
import ZilberPink.SheafComparison.Stalks
import ZilberPink.BKUImages
import ZilberPink.RestrictedLevelArithmetic
import ZilberPink.RationalCurves.Neat

/-!
# Comparing proper period maps and the atypical locus

Left multiplication changes the flat frame. A constant right
factor identifies the two choices of Hodge indices.
-/

namespace ZilberPink.Coordinates.Variation.FlatFlagIso
open Set DomainQuotient
noncomputable section
variable {X : Type} [TopologicalSpace X] {n r : ℕ} {M : ProjectiveModel X n}
  {V W : Variation M r} (u : FlatFlagIso V W) (z : X)

def right : Mat r := ((u.e z).l * V.H z z)⁻¹ * W.H z z

private theorem marked_det : ((u.e z).l * V.H z z).det ≠ 0 := by
  rw [Matrix.det_mul]
  exact mul_ne_zero (u.e z).det_left_ne_zero (V.polarized z z (V.covers z)).basis

theorem align : (u.e z).l * V.H z z * u.right z = W.H z z := by
  rw [right, ← mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (u.marked_det z)), one_mul]

theorem right_det : (u.right z).det ≠ 0 := by
  have h := (W.polarized z z (W.covers z)).basis
  rw [← u.align z, Matrix.det_mul] at h
  exact right_ne_zero_of_mul h

private theorem step_mul (a : Fin r → ℤ) (L A : Mat r) (p : ℤ) :
    step a (L * A) p = L.mulVec '' step a A p := columnSpace_mul _ _ _

theorem right_step (p : ℤ) : step W.label (u.right z) p = step V.label 1 p := by
  rw [right, step_mul, ← u.flags z p, ← step_mul,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (u.marked_det z))]

theorem align_step (A : Mat r) (p : ℤ) : step W.label (A * u.right z) p = step V.label A p :=
  step_mul_relabel (u.right_step z) A p

variable [IrreducibleSpace X] (hs : M.Smooth)
include hs in
theorem frames_eq :
    (fun A => (u.e z).l * A * u.right z) '' frames (V.hodgeDomain z) =
      frames (W.hodgeDomain z) := by
  let e := u.e z
  let R := u.right z
  have hr : R.det ≠ 0 := u.right_det z
  have he (A : Mat r) : e.l * A * R ∈ frames (W.hodgeDomain z) ↔ A ∈ frames (V.hodgeDomain z) := by
    refine u.frames_iff hs z ?_ fun p => (u.align_step z _ p).symm
    rw [Matrix.det_mul, Matrix.det_mul, mul_ne_zero_iff, and_iff_left hr, mul_ne_zero_iff,
      and_iff_right e.det_left_ne_zero]
  apply Subset.antisymm
  · rintro _ ⟨A, hA, rfl⟩
    exact (he A).mpr hA
  intro C hC
  have hi : e.l * (e.v * (C * R⁻¹)) * R = C := by
    rw [← mul_assoc e.l, e.lv, one_mul, mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hr), mul_one]
  exact ⟨_, (he _).mp (by rwa [hi]), hi⟩

variable {z} {Γ : Subgroup (RationalChange r)} (hg : V.monodromyGroup z ≤ Γ)
local notation "Γ'" => RationalChange.conjugateGroup (u.e z) Γ
local notation "I" => Identification Γ (V.hodgeDomain z) Γ' (W.hodgeDomain z)

include hs in
theorem identify (hl : V.PreservesDomain z Γ) :
    ∃ E : I, E.ActsByFrame (u.e z) (u.right z) :=
  exists_frame_identification _ (u.right_det z) (u.right_step z) (u.frames_eq z hs)
    (V.isQuotientMap_hodgeDomain hs hl) (W.isQuotientMap_hodgeDomain hs ((u.preservesDomain_iff hs).mpr hl))

/-- The transported frames need only agree on the filtration. -/
theorem period_eq {E : I} (h : E.ActsByFrame (u.e z) (u.right z)) (x : M.Points) :
    E.homeo (V.hodgePeriodMap hg hs x) = W.hodgePeriodMap (u.monodromyGroup_le hg) hs x := by
  letI := M.pathConnected_points
  let γ := PathConnectedSpace.somePath (M.point (M.value x)) (M.point z)
  let A : V.hodgeDomain z := ⟨_, V.transportedFrame_mem_hodgeDomain hs γ⟩
  let C : W.hodgeDomain z := ⟨_, W.transportedFrame_mem_hodgeDomain hs γ⟩
  refine (E.homeo_project A).trans (show project (E.frame A) = project C from ?_)
  apply Subtype.ext
  apply (PolarizedQuotient.mk_eq_iff Γ' _ _).mpr
  refine ⟨1, Subgroup.one_mem _, fun p => ?_⟩
  change step W.label C.val.val p = (1 : Mat r).mulVec '' step W.label (E.frame A).val.val p
  rw [← step_mul, one_mul, h A, u.align_step]
  exact (u.transported_flags γ p).symm

end
end ZilberPink.Coordinates.Variation.FlatFlagIso

/-!
## Independence of both atypicality tests from integral markings

The levels are conjugate by the integral isomorphism at the
reference fiber. Regularity refers to the actual period image.
-/

namespace ZilberPink.Coordinates.Variation.FlatFlagIso
open Set DomainQuotient
noncomputable section
variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
  {V W : Variation M r} (u : FlatFlagIso V W) (hs : M.Smooth) {z : X}
  {Γ : Subgroup (RationalChange r)} (hg : V.monodromyGroup z ≤ Γ)
  (hl : V.PreservesDomain z Γ)
local notation "g'" => u.monodromyGroup_le hg
local notation "Φ" => V.hodgePeriodMap hg hs
local notation "Ψ" => W.hodgePeriodMap g' hs
local notation "S" => V.domainPeriodImage hg (V.hodgeDomain z)
local notation "T" => W.domainPeriodImage g' (W.hodgeDomain z)

include hl in
theorem proper_iff : IsProperMap Φ ↔ IsProperMap Ψ := by
  obtain ⟨E, h⟩ := u.identify hs hl
  have he : E.homeo ∘ Φ = Ψ := funext (u.period_eq hs hg h)
  have hi : E.homeo.symm ∘ Ψ = Φ := by
    rw [← he]
    exact funext fun x => E.homeo.symm_apply_apply _
  exact ⟨fun hp => he ▸ E.homeo.isProperMap.comp hp, fun hp => hi ▸ E.homeo.symm.isProperMap.comp hp⟩

include hs in
private theorem orbit_test (U : Variation M r) (Y : Subvariety X) (a : ℕ) :
    (∃ x, U.GenericByPaths Y x ∧ U.RegularOrbit x a) ↔ a = (U.data.a Y).toNat := by
  constructor
  · rintro ⟨x, hx, ha⟩
    exact (U.regularOrbit_iff hs hx a).mp ha
  intro ha
  obtain ⟨x, hx, hm⟩ := (U.group_isGreatest Y).1
  have hi := (U.genericByPaths_iff_smooth hs).mpr ⟨hx, hm⟩
  exact ⟨x, hi, (U.regularOrbit_iff hs hi a).mpr ha⟩

include hs hl in
/-- No properness is needed for the comparison. -/
theorem atypical_eq : BKU.atypical V hg = BKU.atypical W g' := by
  obtain ⟨E, h⟩ := u.identify hs hl
  have him (Y : Subvariety X) : E.homeo '' S Y = T Y := by
    rw [V.hodgePeriodImage_eq hg hs, W.hodgePeriodImage_eq g' hs, image_image]
    simp only [u.period_eq hs hg h]
  have hr (Y : Subvariety X) t k : Regular (S Y) t k ↔ Regular (T Y) (E.homeo t) k :=
    h.regular_iff (u.right_det z) (him Y) rfl
  have ht (Y : Subvariety X) (a p : ℕ) : BKU.Dimensions V hg Y a p ↔ BKU.Dimensions W g' Y a p := by
    unfold BKU.Dimensions
    rw [orbit_test hs, orbit_test hs, u.data_eq]
    refine and_congr_right fun _ => ?_
    constructor
    · rintro ⟨t, hm, hp⟩
      exact ⟨_, (him Y) ▸ mem_image_of_mem _ hm, (hr Y t p).mp hp⟩
    rintro ⟨s, hm, hp⟩
    obtain ⟨t, hv, rfl⟩ := (him Y).symm ▸ hm
    exact ⟨t, hv, (hr Y t p).mpr hp⟩
  ext Y
  simp only [BKU.atypical, mem_setOf_eq, V.pathSpecial_eq_smooth hs, W.pathSpecial_eq_smooth hs, u.data_eq, ht]
  refine and_congr_right fun _ => or_congr Iff.rfl ?_
  rw [← him Y, forall_mem_image]
  simp only [hr]

end
end ZilberPink.Coordinates.Variation.FlatFlagIso

namespace ZilberPink.Coordinates.StalkVariation
open CategoryTheory LatticeSheaf
variable {B : ModelObj} {r : ℕ} (D E : StalkVariation B.M r) (I : D.lattice ≅ E.lattice)
    (hw : D.weight = E.weight)
    (hF : ∀ x p, complexIso I x '' (D.F x p : Set _) = (E.F x p : Set _))
    {z : B.X} {Γ : Subgroup (RationalChange r)}

/-- At the two corresponding levels, every hypothesis of the proper-map
conjecture transfers and the actual two sets of subvarieties coincide.
There is no compatibility requirement on the chosen polarizations. -/
theorem bku_of_iso (hg : D.atlas.monodromyGroup z ≤ Γ)
    (hi : Γ ≤ D.atlas.integralIdentityGroup B.smooth z)
    (hf : Γ.relIndex (D.atlas.integralGenericGroup B.smooth z) ≠ 0)
    (hn : NeatLevel Γ) :
    let Γ' := ((D.flatFlagIso E I hw hF).e z).conjugateGroup Γ
    ∃ hg' : E.atlas.monodromyGroup z ≤ Γ',
      Γ' ≤ E.atlas.integralIdentityGroup B.smooth z ∧
      Γ'.relIndex (E.atlas.integralGenericGroup B.smooth z) ≠ 0 ∧ NeatLevel Γ' ∧
      (IsProperMap (D.atlas.hodgePeriodMap hg B.smooth) ↔ IsProperMap (E.atlas.hodgePeriodMap hg' B.smooth)) ∧
      BKU.atypical D.atlas hg = BKU.atypical E.atlas hg' := by
  let u := D.flatFlagIso E I hw hF
  have hl := (D.atlas.arithmeticLevel_of_connected B.smooth z hi hf).1
  refine ⟨u.monodromyGroup_le hg, ?_, ?_, hn.conjugate _, u.proper_iff B.smooth hg hl,
    u.atypical_eq B.smooth hg hl⟩
  · rw [u.integralIdentityGroup_eq B.smooth z]
    exact (u.e z).conjugateGroup_mono hi
  · change ((u.e z).conjugateGroup Γ).relIndex (E.atlas.integralGenericGroup B.smooth z) ≠ 0
    rwa [u.integralGenericGroup_eq B.smooth z, RationalChange.relIndex_conjugateGroup]

end ZilberPink.Coordinates.StalkVariation
