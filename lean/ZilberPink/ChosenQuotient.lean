import ZilberPink.PeriodQuotient
import ZilberPink.SmoothImage

/-!
# Choosing a quotient for the period map

In a reference marking choose any group of rational changes
of basis containing the monodromy. Flags modulo that group
form a quotient of sets. Holomorphic frame germs in the full
inverse image of the period image compute the same maximal
rank for every such choice. No topology on the quotient,
freeness of the action or comparison of singular loci is used.
-/

namespace ZilberPink.Coordinates

open Set

variable {r : ℕ}

namespace RationalChange

private theorem one_rational (i j : Fin r) : ∃ q : ℚ, (q : ℂ) = (1 : Mat r) i j := by
  by_cases h : i = j
  · subst i
    exact ⟨1, by simp⟩
  · exact ⟨0, by simp [h]⟩

noncomputable instance : Group (RationalChange r) where
  mul := comp
  one := ⟨1, 1, one_mul _, one_mul _, one_rational, one_rational⟩
  inv := reverse
  mul_assoc e f g := eq_of_left_eq (mul_assoc e.l f.l g.l)
  one_mul e := eq_of_left_eq (one_mul e.l)
  mul_one e := eq_of_left_eq (mul_one e.l)
  inv_mul_cancel e := eq_of_left_eq e.vl

@[simp] theorem one_l : (1 : RationalChange r).l = 1 := rfl
@[simp] theorem mul_l (e f : RationalChange r) : (e * f).l = e.l * f.l := rfl
@[simp] theorem inv_l (e : RationalChange r) : e⁻¹.l = e.v := rfl

private theorem one_image (S : Set (Vec r)) : (1 : RationalChange r).l.mulVec '' S = S := by
  rw [one_l, show (1 : Mat r).mulVec = id from funext Matrix.one_mulVec, image_id]

private theorem inv_image (e : RationalChange r) (S : Set (Vec r)) :
    e⁻¹.l.mulVec '' (e.l.mulVec '' S) = S := by
  rw [← comp_image, show e⁻¹.comp e = 1 from inv_mul_cancel e, one_image]

end RationalChange

/-- Frames are identified when their filtrations agree after
a change of basis belonging to the chosen subgroup. -/
def flagSetoid (a : Fin r → ℤ) (Γ : Subgroup (RationalChange r)) : Setoid (InvertibleFrame r) where
  r A B := ∃ e ∈ Γ, ∀ p, step a B.val p = e.l.mulVec '' step a A.val p
  iseqv := by
    constructor
    · exact fun A => ⟨1, Γ.one_mem, fun _ => (RationalChange.one_image _).symm⟩
    · rintro A B ⟨e, he, hf⟩
      exact ⟨e⁻¹, Γ.inv_mem he, fun p => by rw [hf, RationalChange.inv_image]⟩
    · rintro A B C ⟨e, he, hf⟩ ⟨f, hg, hh⟩
      exact ⟨f.comp e, Γ.mul_mem hg he, fun p => by rw [hh, hf, RationalChange.comp_image]⟩

def FlagQuotient (a : Fin r → ℤ) (Γ : Subgroup (RationalChange r)) := Quotient (flagSetoid a Γ)

def flagClass (a : Fin r → ℤ) (Γ : Subgroup (RationalChange r)) (B : InvertibleFrame r) :
    FlagQuotient a Γ := Quotient.mk (flagSetoid a Γ) B

theorem flagClass_eq_iff (a : Fin r → ℤ) (Γ : Subgroup (RationalChange r)) (A B : InvertibleFrame r) :
    flagClass a Γ A = flagClass a Γ B ↔ ∃ e ∈ Γ, ∀ p, step a B.val p = e.l.mulVec '' step a A.val p :=
  ⟨Quotient.exact, @Quotient.sound _ (flagSetoid a Γ) A B⟩

namespace Variation

variable {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n} (V : Variation M r)

/-- The subgroup of rational changes realized by based loops. -/
noncomputable def monodromyGroup (z : X) : Subgroup (RationalChange r) where
  carrier := range (V.transportChange : Path (M.point z) (M.point z) → RationalChange r)
  one_mem' := ⟨.refl _, RationalChange.eq_of_left_eq (V.transportChange_refl_l _)⟩
  mul_mem' := by
    rintro _ _ ⟨γ, rfl⟩ ⟨η, rfl⟩
    exact ⟨η.trans γ, V.transportChange_trans η γ⟩
  inv_mem' := by
    rintro _ ⟨γ, rfl⟩
    exact ⟨γ.symm, RationalChange.eq_of_left_eq (V.transportChange_symm_l γ)⟩

variable {z : X} {Γ : Subgroup (RationalChange r)} (hΓ : V.monodromyGroup z ≤ Γ)

/-- Forget the distinction between monodromy translates and
translates by the larger group. -/
def toFlagQuotient : V.PeriodQuotient z → FlagQuotient V.label Γ :=
  Quotient.lift (flagClass V.label Γ) fun A B ⟨γ, h⟩ =>
    (flagClass_eq_iff _ _ A B).mpr ⟨V.transportChange γ, hΓ ⟨γ, rfl⟩, h⟩

@[simp] theorem toFlagQuotient_class (B : InvertibleFrame r) :
    V.toFlagQuotient hΓ (V.periodClass z B) = flagClass V.label Γ B := rfl

theorem toFlagQuotient_surjective : Function.Surjective (V.toFlagQuotient hΓ) := by
  intro b
  obtain ⟨B, rfl⟩ := Quotient.exists_rep b
  exact ⟨V.periodClass z B, rfl⟩

theorem toFlagQuotient_monodromy_bijective (z : X) :
    Function.Bijective (V.toFlagQuotient (z := z) le_rfl) := by
  refine ⟨?_, V.toFlagQuotient_surjective le_rfl⟩
  intro a b h
  obtain ⟨A, rfl⟩ := Quotient.exists_rep a
  obtain ⟨B, rfl⟩ := Quotient.exists_rep b
  obtain ⟨_, ⟨γ, rfl⟩, he⟩ := (flagClass_eq_iff _ _ A B).mp h
  exact (V.periodClass_eq_iff z A B).mpr ⟨γ, he⟩

variable [IrreducibleSpace X]

/-- Compose the period map modulo actual monodromy with the
canonical map to the quotient by the chosen subgroup. -/
noncomputable def chosenPeriodMap : X → FlagQuotient V.label Γ :=
  letI := M.pathConnected_points
  V.toFlagQuotient hΓ ∘ V.periodMap z

theorem chosenPeriodMap_eq_class {x : X} (γ : Path (M.point x) (M.point z)) :
    V.chosenPeriodMap hΓ x = flagClass V.label Γ (V.transportedFrame γ) := by
  letI := M.pathConnected_points
  exact congrArg (V.toFlagQuotient hΓ) (V.periodMap_eq_class γ)

/-- All invertible frames above the image of the subvariety in
the chosen quotient. -/
def chosenImage (Z : Subvariety X) : Set (Mat r) :=
  Subtype.val '' (flagClass V.label Γ ⁻¹' (V.chosenPeriodMap hΓ '' (Z : Set X)))

theorem mem_chosenImage_iff (Z : Subvariety X) (B : Mat r) :
    B ∈ V.chosenImage hΓ Z ↔ B.det ≠ 0 ∧ ∃ x ∈ (Z : Set X), ∃ γ : Path (M.point x) (M.point z),
      ∃ e ∈ Γ, ∀ p, step V.label B p = (e.comp (V.transportChange γ)).l.mulVec '' step V.label (V.H x x) p := by
  constructor
  · rintro ⟨A, ⟨x, hx, h⟩, rfl⟩
    letI := M.pathConnected_points
    let γ := PathConnectedSpace.somePath (M.point x) (M.point z)
    rw [V.chosenPeriodMap_eq_class hΓ γ, flagClass_eq_iff] at h
    obtain ⟨e, he, h⟩ := h
    exact ⟨A.property, x, hx, γ, e, he, fun p => by rw [h, V.step_transportedFrame, RationalChange.comp_image]⟩
  · rintro ⟨hB, x, hx, γ, e, he, hf⟩
    refine ⟨⟨B, hB⟩, ⟨x, hx, ?_⟩, rfl⟩
    rw [V.chosenPeriodMap_eq_class hΓ γ, flagClass_eq_iff]
    exact ⟨e, he, fun p => by rw [V.step_transportedFrame, ← RationalChange.comp_image]; exact hf p⟩

theorem periodImage_subset_chosenImage (Z : Subvariety X) : V.periodImage Z z ⊆ V.chosenImage hΓ Z := by
  rintro B ⟨hd, x, hx, γ, hf⟩
  refine (V.mem_chosenImage_iff hΓ Z B).mpr ⟨hd, x, hx, γ, 1, Γ.one_mem, fun p => ?_⟩
  rw [RationalChange.comp_image, RationalChange.one_image, hf]

theorem chosenImage_subset_rationalImage (Z : Subvariety X) : V.chosenImage hΓ Z ⊆ V.rationalImage Z := by
  intro B hB
  obtain ⟨hd, x, hx, γ, e, _, hf⟩ := (V.mem_chosenImage_iff hΓ Z B).mp hB
  exact ⟨hd, x, hx, e.comp (V.transportChange γ), hf⟩

theorem chosenImage_mono {Γ' : Subgroup (RationalChange r)} (h : Γ ≤ Γ') (Z : Subvariety X) :
    V.chosenImage hΓ Z ⊆ V.chosenImage (hΓ.trans h) Z := by
  intro B hB
  obtain ⟨hd, x, hx, γ, e, he, hf⟩ := (V.mem_chosenImage_iff hΓ Z B).mp hB
  exact (V.mem_chosenImage_iff (hΓ.trans h) Z B).mpr ⟨hd, x, hx, γ, e, h he, hf⟩

theorem chosenImage_monodromy (z : X) (Z : Subvariety X) :
    V.chosenImage (z := z) le_rfl Z = V.periodImage Z z := by
  apply Subset.antisymm _ (V.periodImage_subset_chosenImage le_rfl Z)
  intro B hB
  obtain ⟨hd, x, hx, γ, _, ⟨η, rfl⟩, hf⟩ := (V.mem_chosenImage_iff le_rfl Z B).mp hB
  exact ⟨hd, x, hx, γ.trans η, by rwa [V.transportChange_trans]⟩

theorem chosenImage_top (z : X) (Z : Subvariety X) :
    V.chosenImage (z := z) le_top Z = V.rationalImage Z := by
  apply Subset.antisymm (V.chosenImage_subset_rationalImage le_top Z)
  rintro B ⟨hd, x, hx, e, he⟩
  letI := M.pathConnected_points
  let γ := PathConnectedSpace.somePath (M.point x) (M.point z)
  let f := V.transportChange γ
  refine (V.mem_chosenImage_iff le_top Z B).mpr ⟨hd, x, hx, γ, e * f⁻¹, Subgroup.mem_top _, ?_⟩
  rwa [show (e * f⁻¹).comp f = e from inv_mul_cancel_right e f]

/-- The largest differential rank in the pulled-back image is
independent of the chosen subgroup and reference point. -/
theorem chosenImage_isGreatest (Z : Subvariety X) :
    IsGreatest (flagGermRanks V.label (V.chosenImage hΓ Z)) (V.data.p Z) := by
  letI := M.pathConnected_points
  exact V.imageRank_isGreatest (fun _ _ => PathConnectedSpace.joined _ _)
    (V.periodImage_subset_chosenImage hΓ Z) (V.chosenImage_subset_rationalImage hΓ Z)

/-- The group and real-orbit tests use the original variation.
Only the frame set for the period rank uses the chosen quotient. -/
def chosenImageDefect (Z : Subvariety X) (δ : ℤ) : Prop :=
  ∃ x, V.GenericByPaths Z x ∧ ∃ a p : ℤ,
    IsGreatest (orbitGermRanks V.label (realIdentityGroup (V.markedGroup x x)) (V.H x x)) a ∧
    IsGreatest (flagGermRanks V.label (V.chosenImage hΓ Z)) p ∧ δ = a - p

def chosenImageNumerical : Set (Subvariety X) :=
  {Z | Z ∈ V.pathSpecial ∧ ∃ δ b, V.chosenImageDefect hΓ Z δ ∧
    V.chosenImageDefect hΓ (whole X) b ∧ δ < b}

def ChosenImageLocusConclusion (A : Set X) : Prop :=
  FiniteLocus (V.chosenImageNumerical hΓ) ∧
    FiniteLocus (V.chosenImageNumerical hΓ ∪ (V.pathSpecial ∩ inside A))

theorem chosenImageDefect_iff (Z : Subvariety X) (δ : ℤ) :
    V.chosenImageDefect hΓ Z δ ↔ V.imageDefect Z z δ := by
  letI := M.pathConnected_points
  have hc := V.chosenImage_isGreatest hΓ Z
  have hm := V.periodImage_isGreatest Z z
  have he (p : ℤ) : IsGreatest (flagGermRanks V.label (V.chosenImage hΓ Z)) p ↔
      IsGreatest (flagGermRanks V.label (V.periodImage Z z)) p :=
    ⟨fun h => (hc.unique h) ▸ hm, fun h => (hm.unique h) ▸ hc⟩
  simp only [chosenImageDefect, imageDefect, he]

theorem chosenImageNumerical_eq : V.chosenImageNumerical hΓ = V.imageNumerical z := by
  simp only [chosenImageNumerical, imageNumerical, V.chosenImageDefect_iff hΓ]

/-- The same test set must be used on both sides. The lemma
does not identify singular loci in different quotients. -/
theorem chosenImageLocusConclusion_iff (A : Set X) :
    V.ChosenImageLocusConclusion hΓ A ↔ V.ImageLocusConclusion z A := by
  rw [ChosenImageLocusConclusion, V.chosenImageNumerical_eq hΓ]
  rfl

theorem chosenImageLocusConclusion_iff_smooth (hs : M.Smooth) (A : Set X) :
    V.ChosenImageLocusConclusion hΓ A ↔ LocusConclusion V.data A :=
  (V.chosenImageLocusConclusion_iff hΓ A).trans (V.imageLocusConclusion_iff_smooth hs z A)

/-- For a subset of the chosen quotient, the second test asks
that the *whole* period image of the special subvariety lie there. -/
theorem chosenImageLocusConclusion_preimage_iff (T : Set (FlagQuotient V.label Γ)) :
    V.ChosenImageLocusConclusion hΓ (V.chosenPeriodMap hΓ ⁻¹' T) ↔
      FiniteLocus (V.chosenImageNumerical hΓ) ∧
        FiniteLocus (V.chosenImageNumerical hΓ ∪
          {Z | Z ∈ V.pathSpecial ∧ V.chosenPeriodMap hΓ '' (Z : Set X) ⊆ T}) := by
  simp only [image_subset_iff]
  rfl

/-- A conditional transfer for a factorization of this specific
period map. The topology on the intermediate space is used for
Zariski continuity and dominance. -/
theorem chosenPeriodMap_closed_preimage {Y : Type*} [TopologicalSpace Y]
    {f : X → Y} {ι : Y → FlagQuotient V.label Γ} (he : V.chosenPeriodMap hΓ = ι ∘ f)
    (hi : Function.Injective ι) (hf : Continuous f) (hd : DenseRange f)
    {T : Set Y} (hT : IsClosed T) (hne : T ≠ univ) :
    IsClosed (V.chosenPeriodMap hΓ ⁻¹' (ι '' T)) ∧ V.chosenPeriodMap hΓ ⁻¹' (ι '' T) ≠ univ := by
  rw [he, preimage_comp, preimage_image_eq _ hi]
  refine ⟨hT.preimage hf, fun h => hne ?_⟩
  have hsub : range f ⊆ T := by
    rintro _ ⟨x, rfl⟩
    exact show x ∈ f ⁻¹' T from h.symm ▸ mem_univ x
  exact eq_univ_of_forall fun y => closure_minimal hsub hT (hd y)

end Variation
end ZilberPink.Coordinates
