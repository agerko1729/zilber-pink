import ZilberPink.MarkedImage

/-!
# The period map modulo ambient monodromy

Identify frames whose flags agree after transport around a based
loop. This quotient of sets carries no chosen analytic structure.
Its definition uses only the monodromy of the given variation.
-/

namespace ZilberPink.Coordinates

open Set

abbrev InvertibleFrame (r : ℕ) := {B : Mat r // B.det ≠ 0}

namespace Variation

variable {X : Type} [TopologicalSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r)

@[simp] theorem transportChange_refl_l (u : M.Points) : (V.transportChange (.refl u)).l = 1 := by
  simp [transportChange, RationalChange.ofLattice, LinearMap.toMatrix'_id]

@[simp] theorem transportChange_symm_l {u v : M.Points} (γ : Path u v) :
    (V.transportChange γ.symm).l = (V.transportChange γ).v := by
  rw [transportChange, V.latticeTransport_symm]
  rfl

private theorem transportChange_refl_image (u : M.Points) (S : Set (Vec r)) :
    (V.transportChange (.refl u)).l.mulVec '' S = S := by
  rw [V.transportChange_refl_l, show (1 : Mat r).mulVec = id from funext Matrix.one_mulVec, image_id]

private theorem transportChange_symm_image {u v : M.Points} (γ : Path u v) (S : Set (Vec r)) :
    (V.transportChange γ.symm).l.mulVec '' ((V.transportChange γ).l.mulVec '' S) = S := by
  rw [V.transportChange_symm_l, image_image]
  simp only [Matrix.mulVec_mulVec, RationalChange.vl, Matrix.one_mulVec, image_id']

/-- Two frames in the marking at `z` give equivalent filtrations
if an ambient loop carries the first filtration to the second. -/
def periodSetoid (z : X) : Setoid (InvertibleFrame r) where
  r A B := ∃ γ : Path (M.point z) (M.point z),
    ∀ p, step V.label B.val p = (V.transportChange γ).l.mulVec '' step V.label A.val p
  iseqv := by
    constructor
    · intro A
      exact ⟨.refl _, fun _ => (V.transportChange_refl_image _ _).symm⟩
    · rintro A B ⟨γ, h⟩
      refine ⟨γ.symm, fun p => ?_⟩
      rw [h, V.transportChange_symm_image]
    · rintro A B C ⟨γ, h⟩ ⟨η, h'⟩
      refine ⟨γ.trans η, fun p => ?_⟩
      rw [V.transportChange_trans, RationalChange.comp_image, h', h]

/-- Flags at the reference point modulo ambient monodromy. -/
def PeriodQuotient (z : X) := Quotient (V.periodSetoid z)

def periodClass (z : X) (B : InvertibleFrame r) : V.PeriodQuotient z :=
  Quotient.mk (V.periodSetoid z) B

theorem periodClass_eq_iff (z : X) (A B : InvertibleFrame r) :
    V.periodClass z A = V.periodClass z B ↔ ∃ γ : Path (M.point z) (M.point z),
      ∀ p, step V.label B.val p = (V.transportChange γ).l.mulVec '' step V.label A.val p :=
  ⟨Quotient.exact, @Quotient.sound _ (V.periodSetoid z) A B⟩

variable {x z : X}

/-- A representative obtained along a specified path. -/
noncomputable def transportedFrame (γ : Path (M.point x) (M.point z)) : InvertibleFrame r :=
  ⟨(V.transportChange γ).l * V.H x x, by
    rw [Matrix.det_mul]
    exact mul_ne_zero (V.transportChange γ).det_left_ne_zero (V.polarized _ _ (V.covers x)).basis⟩

theorem step_transportedFrame (γ : Path (M.point x) (M.point z)) (p : ℤ) :
    step V.label (V.transportedFrame γ).val p = (V.transportChange γ).l.mulVec '' step V.label (V.H x x) p :=
  columnSpace_mul _ _ _

/-- Transport along either path yields the same class. -/
theorem periodClass_transportedFrame (γ η : Path (M.point x) (M.point z)) :
    V.periodClass z (V.transportedFrame γ) = V.periodClass z (V.transportedFrame η) := by
  refine (V.periodClass_eq_iff z _ _).mpr ⟨γ.symm.trans η, fun p => ?_⟩
  rw [V.transportChange_trans, RationalChange.comp_image, V.step_transportedFrame γ,
    V.transportChange_symm_image, V.step_transportedFrame η]

variable [PathConnectedSpace M.Points]

/-- Transport the filtration to `z` and take its monodromy class. -/
noncomputable def periodMap (z : X) (x : X) : V.PeriodQuotient z :=
  V.periodClass z (V.transportedFrame (PathConnectedSpace.somePath (M.point x) (M.point z)))

theorem periodMap_eq_class (γ : Path (M.point x) (M.point z)) :
    V.periodMap z x = V.periodClass z (V.transportedFrame γ) :=
  V.periodClass_transportedFrame _ γ

theorem periodMap_eq_periodClass_iff (z x : X) (B : InvertibleFrame r) :
    V.periodMap z x = V.periodClass z B ↔ ∃ γ : Path (M.point x) (M.point z),
      ∀ p, step V.label B.val p = (V.transportChange γ).l.mulVec '' step V.label (V.H x x) p := by
  constructor
  · intro h
    let γ := PathConnectedSpace.somePath (M.point x) (M.point z)
    obtain ⟨η, he⟩ := (V.periodClass_eq_iff z (V.transportedFrame γ) B).mp h
    refine ⟨γ.trans η, fun p => ?_⟩
    rw [V.transportChange_trans, RationalChange.comp_image, he, V.step_transportedFrame]
  · rintro ⟨γ, h⟩
    rw [V.periodMap_eq_class γ, V.periodClass_eq_iff]
    refine ⟨.refl _, fun p => ?_⟩
    rw [V.transportChange_refl_image, V.step_transportedFrame, h]

/-- Pulling the period image back to frames recovers exactly the
filtrations transported along all ambient paths. -/
theorem preimage_periodMap_image (Z : Subvariety X) (z : X) :
    V.periodClass z ⁻¹' (V.periodMap z '' (Z : Set X)) = Subtype.val ⁻¹' V.periodImage Z z := by
  ext B
  constructor
  · rintro ⟨x, hx, he⟩
    exact ⟨B.property, x, hx, (V.periodMap_eq_periodClass_iff z x B).mp he⟩
  · rintro ⟨_, x, hx, h⟩
    exact ⟨x, hx, (V.periodMap_eq_periodClass_iff z x B).mpr h⟩

theorem periodImage_eq_preimage (Z : Subvariety X) (z : X) :
    V.periodImage Z z = Subtype.val '' (V.periodClass z ⁻¹' (V.periodMap z '' (Z : Set X))) := by
  rw [V.preimage_periodMap_image]
  exact Subset.antisymm (fun B h => ⟨⟨B, h.1⟩, h, rfl⟩) (image_preimage_subset _ _)

end Variation
end ZilberPink.Coordinates
