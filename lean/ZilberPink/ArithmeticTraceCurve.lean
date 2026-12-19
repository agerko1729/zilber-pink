import ZilberPink.ArithmeticTraceFixed
import ZilberPink.ArithmeticTraceBound
import ZilberPink.ArithmeticTraceField
import ZilberPink.RiemannArithmeticProjection

/-!
# Finite arithmetic trace orbits on a projected smooth curve
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

namespace ProjectiveModel.CurveProjection.Arithmetic

open RiemannCover ZilberPink.Arithmetic Trace

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    {P : Finset ℂ} {G : M.CurveProjection P} (hG : G.Arithmetic) {x : X} (hx : M.AlgebraicPoint x)

/-- Inclusion in the absolute Galois group of the rationals. -/
def inclusion : hG.galoisGroup hx →* GalQ :=
  (RiemannCover.galoisGroup (G.planePoint x)).subtype.comp (hG.galoisGroup hx).subtype

def FiniteTrace (V : Variation M r) : Prop :=
  (traceOrbit (hG.galoisAction hx) (matrixTrace (V.dyadicPi x))).Finite

/-- A single finite normal extension works for *all finite orbits* of bounded rank. -/
theorem uniform_trace_field (hs : M.Smooth) (R : ℕ) :
    ∃ E : IntermediateField ℚ Kbar, FiniteDimensional ℚ E ∧ Normal ℚ E ∧
      E.fixingSubgroup ≤ (hG.inclusion hx).range ∧
      let U := E.fixingSubgroup.comap (hG.inclusion hx)
      U.FiniteIndex ∧ ∀ r ≤ R, ∀ V : Variation M r,
        (hG.FiniteTrace hx V ↔ ∀ g ∈ U, ∀ y,
          matrixTrace (V.dyadicPi x) (hG.galoisAction hx g y) = matrixTrace (V.dyadicPi x) y) ∧
        (hG.FiniteTrace hx V → (traceOrbit (hG.galoisAction hx) (matrixTrace (V.dyadicPi x))).ncard ≤ U.index) := by
  haveI := hG.compactSpace_galoisGroup hx
  let α := hG.galoisAction hx
  have ha := hG.continuous_galoisAction_apply hx
  have hc (y : M.LoopCompletion x) : Continuous (fun g => α g y) :=
    (hG.continuous_galoisAction hx).comp (f := fun g => (g,y)) (continuous_id.prodMk continuous_const)
  have ho := (RiemannCover.isOpen_galoisGroup hG.punctures (hG.planePoint_algebraic hx)).isOpenMap_subtype_val
  obtain ⟨E,hE,hN,h,hf,hk⟩ := exists_trace_field α ha hs hc (hG.inclusion hx)
    (Subtype.val_injective.comp Subtype.val_injective) (continuous_subtype_val.comp continuous_subtype_val)
    (ho.comp (hG.isOpen_galoisGroup hx).isOpenMap_subtype_val) R
  refine ⟨E,hE,hN,h,hf,fun r hr V => ?_⟩
  let U := E.fixingSubgroup.comap (hG.inclusion hx)
  letI := hf
  have hfix (ht : hG.FiniteTrace hx V) (g) (hg : g ∈ U) := V.traceKernel_fixes hs α ha hr ht (hk hg)
  exact ⟨⟨hfix,fun hp => (finite_trace_of_fixed _ _ U hp).1⟩,
    fun ht => (finite_trace_of_fixed _ _ U (hfix ht)).2⟩

end ProjectiveModel.CurveProjection.Arithmetic

end
end ZilberPink.Coordinates
