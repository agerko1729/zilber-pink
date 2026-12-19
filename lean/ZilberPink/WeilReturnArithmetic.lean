import ZilberPink.WeilReturnRate
import ZilberPink.ArithmeticCurveAdjoint

/-!
# Small integer residues suffice on the projected curve itself

The arithmetic hypothesis only concerns reduced Galois
translates of the original integer trace. It is also
necessary for the existence of the split adjoint extension
when applied to the moving system.
-/

namespace ZilberPink.Coordinates.ProjectiveModel.CurveProjection.Arithmetic

open Set Filter Trace.ShortWords

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    {P : Finset ℂ} {G : M.CurveProjection P} (hG : G.Arithmetic) {x : X} (hx : M.AlgebraicPoint x)
    (hs : M.Smooth) (V : Variation M r)

def SmallTraceReturns : Prop :=
  ∃ S : Set (M.Loops x), S.Finite ∧ Submonoid.closure S = ⊤ ∧
    ∃ᶠ n in atTop, Passes (V.integerPiMatrices x) (hG.galoisAction hx) S n

include hs in
theorem finiteTrace_iff_smallTraceReturns : hG.FiniteTrace hx V ↔ hG.SmallTraceReturns hx V := by
  constructor
  · intro hf
    obtain ⟨S,hS,hg⟩ := M.finite_alphabet hs (M.point x)
    exact ⟨S,hS,hg,(eventually_passes _ _ hS hf).frequently⟩
  rintro ⟨S,hS,hg,hp⟩
  exact (finite_iff_frequently_passes _ _ (hG.continuous_galoisAction_apply hx) hg hS
    (V.semisimple_integerPiMatrices hs x)).mpr hp

theorem hasAdjoint_iff_smallTraceReturns {hs : M.Smooth} {V : Variation M r} (D : V.MonodromySplit hs x) :
    hG.HasAdjoint hx D ↔ hG.SmallTraceReturns hx D.moving.variation :=
  (hG.hasAdjoint_iff hx D).trans (hG.finiteTrace_iff_smallTraceReturns hx hs _)

end ZilberPink.Coordinates.ProjectiveModel.CurveProjection.Arithmetic
