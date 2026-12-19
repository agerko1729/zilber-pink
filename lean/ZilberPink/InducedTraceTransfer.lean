import ZilberPink.InducedTraceSheet
import ZilberPink.InducedTraceValues
import ZilberPink.AdjointTraceShort
import ZilberPink.RiemannArithmeticIndex
import ZilberPink.AACCover

/-!
# Passing finite character orbits to the direct image along a finite covering
-/

namespace ZilberPink.Coordinates.DirectImage.Charts

open Arithmetic Tannakian Set Trace
noncomputable section

variable {X Y B : Type} [TopologicalSpace X] [IrreducibleSpace X] [TopologicalSpace Y]
    [IrreducibleSpace Y] {m n q r : ℕ} {M : ProjectiveModel X m} {N : ProjectiveModel Y n}
    {f : X → Y} {h : M.RegularInCharts N f} (C : Charts h q) (V : Variation M r)
    (x : X) (hs : N.Smooth) (hi : (h.loops x).range.FiniteIndex)
    {α : B → MulAut (N.LoopCompletion (f x))} {β : B → MulAut (M.LoopCompletion x)}
    (ha : ∀ b, Continuous (α b)) (he : ∀ b g, h.completed x (β b g) = α b (h.completed x g))

include hs hi ha he in
theorem finite_dyadic_push (hf : (traceOrbit β (matrixTrace (V.dyadicPi x))).Finite) :
    (traceOrbit α (matrixTrace ((C.push V).dyadicPi (f x)))).Finite := by
  let u := h.completed x
  have ho : IsOpen (u.range : Set (N.LoopCompletion (f x))) := isOpen_completedMap_range _ hi
  haveI := u.range.quotient_finite_of_isOpen ho
  have hu : u.range.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  let ρ := fun b => ((C.push V).dyadicPi (f x)).comp (α b).toMonoidHom
  let σ := fun b => (V.dyadicPi x).comp (β b).toMonoidHom
  let L := insertAt (r := r) (K := ℚ_[2]) (C.mark x)
  have hL : ∀ b, Generates (ρ b) L := fun b => (C.generates_dyadic V x).substitute (α b)
  have hρ (b : B) (g : M.LoopCompletion x) : ρ b (u g) * L = L * σ b g := by
    change (C.push V).dyadicPi (f x) (α b (h.completed x g)) * L = _
    rw [← he]
    exact (C.dyadic_mark V x (β b g)).symm
  exact (C.push V).finite_dyadic_of_values ha hs fun g => finite_values_of_induction u hu ρ σ L hL hρ hf (eta _ g)

end
end ZilberPink.Coordinates.DirectImage.Charts
