import ZilberPink.NFFixedPart
import ZilberPink.FMEquivalence
import ZilberPink.MOFixedPart

/-!
# Period rank zero and finite monodromy on a smooth base
-/

namespace ZilberPink.Coordinates

open Set FixedPart SplitAnalytic

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}

theorem piece_iff_component {a : Fin r → ℤ} {B : Mat r} (hd : B.det ≠ 0) (v : Vec r) (p : ℤ) :
    v ∈ piece a B p ↔ hodgeComponent a B v p = v := by
  constructor
  · intro hv
    rw [component_eq, project_piece hd hv, project_piece hd hv, above, if_pos le_rfl,
      above, if_neg (by omega : ¬ p + 1 ≤ p), one_smul, zero_smul, sub_zero]
  · intro h
    rw [← h]
    exact hodgeComponent_mem ..

namespace Variation

variable (V : Variation M r) (hs : M.Smooth) {z : X}

include hs

theorem piece_transported_eq_of_finite_monodromy_smooth
    (hΓ : (V.monodromyGroup z : Set (RationalChange r)).Finite) {x y : X}
    (γ : Path (M.point x) (M.point z)) (η : Path (M.point y) (M.point z)) (p : ℤ) :
    piece V.label (V.transportedFrame γ).val p = piece V.label (V.transportedFrame η).val p := by
  ext v
  have hv : V.FiniteMonodromyOrbit z v := hΓ.image _
  rw [piece_iff_component (V.polarized_transportedFrame γ).basis,
    piece_iff_component (V.polarized_transportedFrame η).basis,
    V.transportedComponent_of_finiteOrbit_smooth hs hv γ, V.transportedComponent_of_finiteOrbit_smooth hs hv η]

theorem period_eq_zero_of_finite_monodromy_smooth (hΓ : (V.monodromyGroup z : Set (RationalChange r)).Finite) :
    V.data.p (whole X) = 0 := by
  letI := M.pathConnected_points
  apply V.period_eq_zero_of_chosenPeriodMap_constant (z := z) le_rfl
  intro x _ y _
  let γ := PathConnectedSpace.somePath (M.point x) (M.point z)
  let η := PathConnectedSpace.somePath (M.point y) (M.point z)
  rw [V.chosenPeriodMap_eq_class le_rfl γ, V.chosenPeriodMap_eq_class le_rfl η, flagClass_eq_iff]
  have he (p : ℤ) : (1 : RationalChange r).l.mulVec '' piece V.label (V.transportedFrame γ).val p =
      piece V.label (V.transportedFrame η).val p := by
    rw [RationalChange.one_l, show (1 : Mat r).mulVec = id from funext Matrix.one_mulVec, image_id]
    exact V.piece_transported_eq_of_finite_monodromy_smooth hs hΓ γ η p
  refine ⟨1, (V.monodromyGroup z).one_mem, fun p => ?_⟩
  exact ((1 : RationalChange r).step_image (V.transportedFrame γ).property (V.transportedFrame η).property he p).symm

theorem period_zero_iff_finite_monodromy_smooth (z : X) :
    V.data.p (whole X) = 0 ↔ (V.monodromyGroup z : Set (RationalChange r)).Finite :=
  ⟨fun hp => V.finite_monodromy_of_period_zero hs hp z, V.period_eq_zero_of_finite_monodromy_smooth hs⟩

end Variation

theorem ProjectiveModel.fixedPart (M : ProjectiveModel X n) (hs : M.Smooth) : M.FixedPart := by
  constructor
  · intro r V _ z v hv e he t
    rw [V.monodromy_torusOperator_smooth hs (V.finiteOrbit_of_fixed hv) he t, hv e he]
  · intro r V _ z h
    exact V.period_eq_zero_of_finite_monodromy_smooth hs h

end ZilberPink.Coordinates
