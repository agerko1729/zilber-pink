import ZilberPink.WeilResidueLineTest
import ZilberPink.WeilResidueProportion
import ZilberPink.ArithmeticCurveAdjoint

/-!
# A finite-word Hodge return test on arithmetic curves

For a fixed algebraic line, the comparison characters may
come from arbitrary nearby complex configurations. The
arithmetic input is the proportion of distinct reduced
Galois translates matched word by word.
-/

namespace ZilberPink.Coordinates

open Set Trace.ShortWords ZilberPink.Arithmetic

namespace AffineLine

variable {P : Finset ℂ} (hP : ∀ a ∈ P, IsAlgebraic ℚ a) {x : Space P}
    (hx : IsAlgebraic ℚ (planePoint x).val) {r : ℕ} (V : Variation (model P) r)

def HodgeReturns : Prop :=
  ∃ S : Set ((model P).Loops x), S.Finite ∧ Submonoid.closure S = ⊤ ∧
    Proportion (V.integerPiMatrices x) (galoisAction hP hx) S (nearHodgeTraces x r)

theorem finite_traceOrbit_iff_hodgeReturns :
    (traceOrbit (galoisAction hP hx) (matrixTrace (V.dyadicPi x))).Finite ↔ HodgeReturns hP hx V := by
  constructor
  · intro hf
    obtain ⟨S,hS,hg⟩ := (model P).finite_alphabet (smooth P) ((model P).point x)
    exact ⟨S,hS,hg,proportion_of_finite _ _ (mem_nearHodgeTraces x V) hf⟩
  rintro ⟨S,hS,hg,hp⟩
  exact finite_of_proportion _ _ (galoisAction_apply_continuous hP hx) hg hS (finite_nearHodgeTraces x r) hp

end AffineLine

namespace ProjectiveModel.CurveProjection.Arithmetic

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    {P : Finset ℂ} {G : M.CurveProjection P} (hG : G.Arithmetic) {x : X} (hx : M.AlgebraicPoint x)

theorem finiteTrace_of_hodgeReturns (hs : M.Smooth) {q : ℕ} (C : DirectImage.Charts G.regular q) (V : Variation M r)
    (h : AffineLine.HodgeReturns hG.punctures (x := G.f x) (hG.planePoint_algebraic hx) (C.push V)) :
    hG.FiniteTrace hx V :=
  hG.finiteTrace_of_push hx hs C V ((AffineLine.finite_traceOrbit_iff_hodgeReturns _ _ _).mpr h)

theorem hasAdjoint_of_hodgeReturns {hs : M.Smooth} {V : Variation M r} (D : V.MonodromySplit hs x)
    {q : ℕ} (C : DirectImage.Charts G.regular q)
    (h : AffineLine.HodgeReturns hG.punctures (x := G.f x) (hG.planePoint_algebraic hx) (C.push D.moving.variation)) :
    hG.HasAdjoint hx D :=
  (hG.hasAdjoint_iff hx D).mpr (hG.finiteTrace_of_hodgeReturns hx hs C D.moving.variation h)

end ProjectiveModel.CurveProjection.Arithmetic
end ZilberPink.Coordinates
