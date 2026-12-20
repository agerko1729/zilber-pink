import ZilberPink.ArithmeticPatch
import ZilberPink.BKUFieldEquation
import ZilberPink.BKUFieldPlotProjection

/-!
# Scalar equations for a flat Hodge class on the arithmetic envelope

For a real vector of weight zero, the equations test the negative
slots in an adapted frame. In de Rham coordinates each slot pairs
a regular row with the horizontal section.
-/

namespace ZilberPink.Coordinates

open Filter Matrix
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] [T1Space X] [IrreducibleSpace X]
    {n r s : ℕ} {M : ProjectiveModel X n} {hM : M.StableOverAlgebraics}
    {x : X} {L : M.ImmersedPlot (whole X) x s}

theorem ProjectiveModel.FieldProjection.near_iff (P : ProjectiveModel.FieldProjection hM L)
    {H : X → Prop} :
    M.Near x (fun y => y ∈ (hM.envelope (ZilberPink.point x) : Set X) → H y) ↔
      ∀ᶠ t in 𝓝 0, H (L.g (P.f t)) := by
  refine ⟨fun h => ?_, P.near⟩
  have hn : M.Near (L.g 0) (fun y => y ∈ (hM.envelope (ZilberPink.point x) : Set X) → H y) := by
    rw [L.center]; exact h
  filter_upwards [P.tendsto.eventually (L.plot.eventually_of_near hn), P.lands] with t ht hl
  exact ht hl

namespace Variation.ArithmeticPatch

variable {W : Variation M r} (D : W.ArithmeticPatch L)
    (P : ProjectiveModel.FieldProjection hM L) {u : Vec r}

/-- The row extracting slot `i` from a de Rham vector. -/
def flagRow (i : Fin r) (t : Vec P.d) : Vec r := (D.c (P.f t) * D.S (P.f t))⁻¹ i

theorem regular_flagRow (i : Fin r) : CovariantRow.Regular P.C (D.flagRow P i) := by
  have hd : (D.c (P.f 0) * D.S (P.f 0)).det ≠ 0 := by
    rw [P.origin, Matrix.det_mul]
    exact mul_ne_zero D.invertible D.frame.flags.self_of_nhds.1
  exact RegularOverAlgebraics.matrix_inv (A := fun t => D.c (P.f t) * D.S (P.f t))
    (P.pullback D.deRham D.analytic).flagRegular P.C.analytic.continuousAt hd i

theorem eventually_piece_zero_iff (hw : W.weight = 0) (hu : star u = u) :
    ∀ᶠ t in 𝓝 0, u ∈ piece W.label (W.H D.i (L.g (P.f t))) 0 ↔
      ∀ i, W.label i < 0 →
        ((D.c (P.f t) * D.S (P.f t))⁻¹).mulVec ((D.c (P.f t)).mulVec u) i = 0 := by
  have hi : L.g 0 ∈ W.patch D.i := by rw [L.center]; exact D.mem
  filter_upwards [P.tendsto.eventually (L.plot.eventually_of_near (W.openPatch _ _ hi)),
    P.tendsto.eventually D.frame.flags,
    P.tendsto.eventually ((analytic_det_frame D.analytic).continuousAt.eventually_ne D.invertible)]
    with t ht hf hc
  have h := W.polarized D.i _ ht
  rw [hw] at h
  have hs : step W.label (D.S (P.f t)) 0 = step W.label (W.H D.i (L.g (P.f t))) 0 := hf.2 0
  rw [h.piece_zero_iff_step hu, ← hs, mem_step_iff _ _ (isUnit_iff_ne_zero.mpr hf.1)]
  simp only [not_le, Matrix.mulVec_mulVec, Matrix.mul_inv_rev, mul_assoc,
    (D.c (P.f t)).nonsing_inv_mul (isUnit_iff_ne_zero.mpr hc), mul_one]

/-- Persistence in the fixed marking is equivalent to vanishing of
each negative slot throughout the projected germ. -/
theorem near_piece_zero_iff (hw : W.weight = 0) (hu : star u = u) :
    M.Near x (fun y => y ∈ (hM.envelope (ZilberPink.point x) : Set X) →
      u ∈ piece W.label (W.H D.i y) 0) ↔
      ∀ i, W.label i < 0 → ∀ᶠ t in 𝓝 0, D.flagRow P i t ⬝ᵥ (D.c (P.f t)).mulVec u = 0 := by
  rw [P.near_iff]
  have h := D.eventually_piece_zero_iff P hw hu
  constructor
  · intro hp i hi
    filter_upwards [hp, h] with t ht he
    exact he.mp ht i hi
  · intro hv
    have ha : ∀ᶠ t in 𝓝 0, ∀ i, W.label i < 0 → D.flagRow P i t ⬝ᵥ (D.c (P.f t)).mulVec u = 0 :=
      eventually_all.mpr fun i => eventually_all.mpr (hv i)
    filter_upwards [ha, h] with t ht he
    exact he.mpr ht

end Variation.ArithmeticPatch
end
end ZilberPink.Coordinates
