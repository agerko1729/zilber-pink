import ZilberPink.AdjointMotionCharacters
import ZilberPink.AdjointMotionMark
import ZilberPink.MotionRealizationValues

/-! The original variation and any moving adjoint have equivalent moving trace tests. -/

namespace ZilberPink.AdjointMotion

open Set Function Matrix Coordinates Module
noncomputable section

open Fuchsian PlaneVariation Infinitesimal AffineLine PathCover LogDegree
open ScottMotion Energy.Characters
open scoped Matrix.Norms.Frobenius

variable {P : Finset ℂ} {r : ℕ} {V : Variation (model P) r} {A : ℂ → Mat r} {d : Fin r → ℤ}
    (C : Realization V A) (h : NormalSplit P A d) (x : punctured P)

variable {z : Space P} (D : V.MonodromySplit (smooth P) z)
    {T : ℂ → Mat D.s} {a : Fin D.s → ℤ} (R : Realization D.moving.variation T) (ht : NormalSplit P T a)

private theorem paired_rep (u : Transport x) (g) :
    Paired D (representation (C.based (smooth P) z) h x u g) (representation R ht x u g) :=
  moved_paired D C h R ht u.σ u.e u.mark g

private theorem based_rep (u : Transport x) (g) :
    (representation (C.based (smooth P) z) h x u g).trace = (representation C h x u g).trace :=
  based_trace C h u.σ u.e g

theorem algebraicMotion_iff : AlgebraicMotion C h x ↔ AlgebraicMotion R ht x := by
  rw [algebraic_iff,algebraic_iff]
  simpa only [based_rep] using algebraic_family_iff D (paired_rep C h x D R ht)

theorem countableMotion_iff : CountableMotion C h x ↔ CountableMotion R ht x := by
  rw [countable_iff,countable_iff]
  simpa only [traces,based_rep] using countable_family_iff D (paired_rep C h x D R ht)

theorem finiteCharacters_iff : (characters C h x).Finite ↔ (characters R ht x).Finite := by
  rw [finite_characters_iff,finite_characters_iff]
  simpa only [traces,based_rep] using finite_family_iff D (paired_rep C h x D R ht)

open Equations.Filtered

theorem countableTraces_iff : CountableTraces V x ↔ CountableTraces D.moving.variation x := by
  obtain ⟨F⟩ := (V.planeAtlas (line_curve P)).exists_splitting
  obtain ⟨H⟩ := (D.moving.variation.planeAtlas (line_curve P)).exists_splitting
  let C := Global.realization F.frame
  let R := Global.realization H.frame
  have h := normalSplit_of_splitting F
  have ht := normalSplit_of_splitting H
  rw [countableTraces_iff_one C h,countableTraces_iff_one R ht]
  exact AdjointMotion.countableMotion_iff C h x D R ht

end
end ZilberPink.AdjointMotion
