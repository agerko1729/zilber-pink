import ZilberPink.EulerAffine
import ZilberPink.EulerBlocks
import ZilberPink.EulerEquivariant

/-!
# The moving adjoint of a pair with independent unipotent monodromy
-/

namespace ZilberPink.Legendre

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates UpperCharts

open scoped Matrix.Norms.Frobenius
open AffineLine Fuchsian

namespace Parameter

variable {P : Finset ℂ} {A B : Parameter (model P)} {a b c d : ℂ}
    (hA : A.LinearEnds a b) (hB : B.LinearEnds c d) {x y z : Space P} {hs : (model P).Smooth}
    (hL : A.variation.HasUnipotentLoop B.variation x) (hR : B.variation.HasUnipotentLoop A.variation y)
    (D : (A.variation.directSum B.variation rfl).MonodromySplit hs z)

def pairRealization : Realization (A.variation.directSum B.variation rfl) (pairSystem a b c d) :=
  (A.affineRealization hA).directSum (B.affineRealization hB) rfl

include hL hR in
theorem pairRealization_preserves : ((pairRealization hA hB).based hs z).endomorphisms.Preserves D.E :=
  (A.affineRealization hA).independent_preserves (B.affineRealization hB) rfl hL hR D

def movingRealization : Realization D.moving.variation (movingSystem D.E a b c d) :=
  (pairRealization hA hB).moving D (pairRealization_preserves hA hB hL hR D)

theorem movingRealization_bracket :
    (movingRealization hA hB hL hR D).bracket (D.E.br ℂ) = fun _ => D.E.br ℂ :=
  (pairRealization hA hB).moving_bracket D (pairRealization_preserves hA hB hL hR D)

theorem movingRealization_filtration (u : Space P) (p : ℤ) :
    (movingRealization hA hB hL hR D).filtration u p =
      D.E.A.mulVec ⁻¹' step (EndHodge.label (Fin.append UpperCharts.label UpperCharts.label)) 1 p :=
  (pairRealization hA hB).moving_filtration D (pairRealization_preserves hA hB hL hR D)
    (fun q => (A.affineRealization hA).directSum_standard (B.affineRealization hB) rfl u q
      (A.affineRealization_filtration hA u q) (B.affineRealization_filtration hB u q)) p

theorem movingRealization_arithmetic
    (ha : IsAlgebraic ℚ a) (hb : IsAlgebraic ℚ b) (hc : IsAlgebraic ℚ c) (hd : IsAlgebraic ℚ d) :
    LogarithmicEnds P (movingSystem D.E a b c d) ∧ Equivariant P (movingSystem D.E a b c d) ∧
      EquivariantBracket ((movingRealization hA hB hL hR D).bracket (D.E.br ℂ)) := by
  rw [movingRealization_bracket]
  exact ⟨(movingSystem_logCoefficients _ _ _ _ _ _).logarithmicEnds,
    movingSystem_equivariant _ _ ha hb hc hd, constant_bracket D.E⟩

end Parameter
end
end ZilberPink.Legendre
