import ZilberPink.YRAnalytic
import ZilberPink.YRClosure
import ZilberPink.YRDiagram

/-!
# Flag germs and paired detection on a parameter cover

The flat coordinates may be on a connected covering
space. Each monodromy matrix takes a flag over some
lift to the flag over any specified lift.
-/

namespace ZilberPink.PairedFlags

open Coordinates Filter Set MatrixWords
open scoped Topology

structure ParameterFlags (r : ℕ) where
  Ω : Type
  [topology : TopologicalSpace Ω]
  [connected : PreconnectedSpace Ω]
  label : Fin r → ℤ
  frame : Ω → Mat r
  analytic : ∀ x, FlagAnalyticAt label frame x
  loops : Set (Mat r)
  invertible : ∀ T ∈ loops, T.det ≠ 0
  equivariant : ∀ T ∈ loops, ∀ x, ∃ y, ∀ p,
    T.mulVec '' step label (frame y) p = step label (frame x) p

attribute [instance] ParameterFlags.topology ParameterFlags.connected

namespace ParameterFlags

variable {r : ℕ} (C : ParameterFlags r)

def F (x : C.Ω) (p : ℤ) := stepSpace C.label (C.frame x) p

def Preserves (D : Module.End ℂ (Vec r)) (x : C.Ω) : Prop :=
  FlagGerm C.label C.frame (LinearMap.toMatrix' D) x

theorem conjugate_preserves {D : Module.End ℂ (Vec r)} {x : C.Ω} (h : C.Preserves D x)
    (y : C.Ω) (p : ℤ) (T : Mat r) (ht : T ∈ C.loops) :
    MapsTo (T * LinearMap.toMatrix' D * T⁻¹).mulVec (C.F y p) (C.F y p) := by
  obtain ⟨z,hz⟩ := C.equivariant T ht y
  have he := FlagGerm.continue C.analytic h z
  change MapsTo _ (step C.label (C.frame y) p) (step C.label (C.frame y) p)
  rw [← hz p]
  rintro _ ⟨w,hw,rfl⟩
  refine ⟨_,he p w hw,?_⟩
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, mul_assoc, T.nonsing_inv_mul (isUnit_iff_ne_zero.mpr (C.invertible _ ht)),
    mul_one]

theorem preservesShears {Z : Type*} [AddCommGroup Z] [Module ℂ Z] (π : Vec r →ₗ[ℂ] Z)
    (hu : HasShears π C.loops) {D : Module.End ℂ (Vec r)} {x : C.Ω} (h : C.Preserves D x)
    (y : C.Ω) (p : ℤ) : PreservesShears π (C.F y p) D :=
  preservesShears_of_frameClosure π C.invertible hu (C.conjugate_preserves h y p)

end ParameterFlags

/-- One coefficient block of the suspension after passage to flat coordinates.
The lifting law follows from strictness and the index gap. -/
structure SuspensionBlock (s : ℕ) (U : Submodule ℂ (Vec s)) (b : Vec s) where
  m : ℕ
  q : ℕ
  k : ℕ
  l : ℕ
  diagram : Diagram ℂ (Vec m) (Vec q) (Vec k) (Vec l) (Vec s) (Vec s)
  parameter : ParameterFlags m
  shears : HasShears diagram.π parameter.loops
  center : parameter.Ω
  p : ℤ
  missing : ¬ diagram.π.ker ≤ parameter.F center p
  lifts : ∀ v ∈ U, diagram.Lifts (parameter.F center p) v b

theorem SuspensionBlock.fixes {s : ℕ} {U : Submodule ℂ (Vec s)} {b : Vec s}
    (G : SuspensionBlock s U b) {D D₀ : Module.End ℂ (Vec s)} (A : G.diagram.Operator D D₀)
    {x : G.parameter.Ω} (h : G.parameter.Preserves A.top x)
    (hb : b ≠ 0) (h₀ : D₀ b = b) {v : Vec s} (hv : v ∈ U) : D v = v :=
  A.fixes G.missing (G.parameter.preservesShears _ G.shears h G.center G.p) hb h₀ (G.lifts v hv)

end ZilberPink.PairedFlags
