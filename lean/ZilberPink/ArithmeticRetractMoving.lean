import ZilberPink.ArithmeticRetractSubsystem
import ZilberPink.ArithmeticRetractAdjoint
import ZilberPink.AdjointTraceCriterion

/-!
# Moving Lie descent from an arithmetic realization of the original system

Ordinary irreducibility and positive rigidity index on the
original system suffice, even for a reducible moving adjoint.
-/

namespace ZilberPink.Fuchsian

open Coordinates AffineLine FilteredLine
noncomputable section

variable {P : Finset ℂ} {r s : ℕ} {V : Variation (model P) r} {W : Variation (model P) s}
    {x : Space P} (hp : ∀ t ∈ P, IsAlgebraic ℚ t)
    (D : V.MonodromySplit (smooth P) x)

include hp in
theorem ArithmeticConnection.retract (h : ArithmeticConnection V) {T : Space P → Retract.Rect r s}
    {S : Space P → Retract.Rect s r} (ht : Retract.Flat W V T) (hs : Retract.Flat V W S)
    (hi : ∀ z, S z * T z = 1) : ArithmeticConnection W := by
  obtain ⟨A,hA,hl,⟨C⟩⟩ := h
  exact Retract.of_flat C hl (hA.equivariant hp) hp ht hs hi

include hp in
theorem ArithmeticConnection.subsystem (h : ArithmeticConnection V) {E : IntegralEmbedding r s} (B : V.Subsystem E) :
    ArithmeticConnection B.variation :=
  h.retract hp (Retract.inclusion B) (Retract.inclusion B).adjoint (Retract.projection B)

include hp in
theorem ArithmeticConnection.moving (h : ArithmeticConnection V) : ArithmeticConnection D.moving.variation := by
  obtain ⟨A,hA,hl,⟨C⟩⟩ := h
  exact Retract.of_subsystem D.moving (C.based (smooth P) x).endomorphisms
    (Retract.ends_ad hl) (Retract.equivariant_ad (hA.equivariant hp)) hp

include hp in
theorem ArithmeticConnection.presentation (h : ArithmeticConnection V) :
    ∃ T, Presents D D.moving.variation.label T ∧ Defined P T :=
  (arithmetic_iff_connection D hp).mpr (h.moving hp D)

include hp in
theorem Physical.moving_of_original_index {y : Space P}
    (hi : Scott.Irreducible (V.piMatrices ((model P).point y))) (hr : 0 < rigidityIndex V y) :
    ∃ T, Presents D D.moving.variation.label T ∧ Defined P T := by
  have h : ArithmeticConnection V := Physical.arithmetic_of_index hp hi hr
  exact h.presentation hp D

include hp in
theorem Physical.both_of_original_index (hx : IsAlgebraic ℚ (planePoint x).val)
    (hi : Scott.Irreducible (V.piMatrices ((model P).point x))) (hr : 0 < rigidityIndex V x) :
    HasAdjoint hp hx D ∧ ∃ T, Presents D D.moving.variation.label T ∧ Defined P T :=
  ⟨(hasAdjoint_iff_finiteTrace hp hx D).mpr (finite_traceOrbit_of_index hp hx V hi hr),
    Physical.moving_of_original_index hp D hi hr⟩

end
end ZilberPink.Fuchsian
