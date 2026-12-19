import ZilberPink.ArithmeticTraceCurve
import ZilberPink.RiemannTowerField
import ZilberPink.RiemannFieldArrow

/-!
# A kernel preserved by the pointed Galois action descends on the curve
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

namespace ProjectiveModel.CurveProjection.Arithmetic

open RiemannCover ZilberPink.Arithmetic Trace

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    {P : Finset ℂ} {G : M.CurveProjection P} (hG : G.Arithmetic) {x : X} (hx : M.AlgebraicPoint x)

variable {H : Type} [Group H] (ρ : M.LoopCompletion x →* H)
    (E : IntermediateField ℚ Kbar)

def KernelStable : Prop :=
  ∀ g : hG.galoisGroup hx, hG.inclusion hx g ∈ E.fixingSubgroup →
    ∀ a, ρ (hG.galoisAction hx g a) = 1 ↔ ρ a = 1

omit [IrreducibleSpace X] in
theorem kernelStable_map (he : E.fixingSubgroup ≤ (hG.inclusion hx).range) (hs : hG.KernelStable hx ρ E) :
    G.planeModel.StableKernel (M.point x) hG.punctures (hG.planePoint_algebraic hx) ρ E := by
  intro g hg a
  obtain ⟨k,hk⟩ := he hg
  have hk' : k.val = g := Subtype.ext hk
  subst g
  let α := RiemannCover.galoisAction hG.punctures (hG.planePoint_algebraic hx)
  let S := ρ.ker.map (G.planeCompletion x)
  have h (t : hG.galoisGroup hx) (ht : hG.inclusion hx t ∈ E.fixingSubgroup) :
      ∀ b ∈ S, α t.val b ∈ S := by
    rintro _ ⟨y,hy,rfl⟩
    exact ⟨_,(hs t ht y).mpr hy,hG.galoisAction_val hx t y⟩
  refine ⟨fun hy => ?_,h k hg a⟩
  have hy' := h k⁻¹ (E.fixingSubgroup.inv_mem hg) _ hy
  change (α k.val⁻¹ * α k.val) a ∈ S at hy'
  rw [← map_mul,inv_mul_cancel,map_one] at hy'
  exact hy'

theorem exists_kernel_cover [Finite H] [TopologicalSpace H] [DiscreteTopology H] (hc : Continuous ρ)
    (he : E.fixingSubgroup ≤ (hG.inclusion hx).range) (hs : hG.KernelStable hx ρ E) :
    ∃ T : G.planeModel.Tower (M.point x), T.Realizes ρ ∧ Model.Defined E T.u ∧
      (Model.Defined E (G.planeMark x) → Model.Defined (M := Model.of T.A.joint) E T.u) := by
  haveI : PathConnectedSpace G.planeModel.Ω := M.pathConnected_points
  have hb := TraceBound.base_hasBasis G.smooth.smooth
  have hl : E.fixingSubgroup ≤ RiemannCover.galoisGroup (G.planePoint x) := by
    intro g hg
    obtain ⟨k,rfl⟩ := he hg
    exact k.val.property
  obtain ⟨T,h,h'⟩ := G.planeModel.exists_tower_over (M.point x) hG.punctures (hG.planePoint_algebraic hx)
    ρ E hb hl hc (hG.kernelStable_map hx ρ E he hs)
  exact ⟨T,h,h',fun ht => T.A.defined_joint T.u hG.punctures (hG.planePoint_algebraic hx) hl h'
    (by rw [T.atMark];exact ht)⟩

end ProjectiveModel.CurveProjection.Arithmetic

end
end ZilberPink.Coordinates
