import ZilberPink.GaugeLineBridge
import ZilberPink.PlaneVariationBracket

/-!
# Moving Lie systems in an adapted global frame
-/

namespace ZilberPink.Fuchsian

open Function Set Filter
open Coordinates
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

namespace FilteredLine

variable {P : Finset ℂ} {r : ℕ} {a : Fin r → ℤ} {A B C : Data r} {F G : ℂ → Mat r}

open AffineLine
variable {z : Space P} {n : ℕ} {V : Variation (model P) n} (D : V.MonodromySplit (smooth P) z)

def Presents (b : Fin D.s → ℤ) (U : Data D.s) :=
  RationalInParameter P U ∧ LogarithmicEnds P (U none) ∧
    ∃ H : Realization D.moving.variation (U none),
      (∀ x p, H.filtration x p = step b 1 p) ∧
      ∀ x u v, H.bracket (D.E.br ℂ) x u v = bracket U (coord x) u v

theorem exists_presentation : ∃ U, Presents D D.moving.variation.label U := by
  obtain ⟨U,H,b,hu,hlog,hstep,hb,he⟩ := D.exists_regular_bracket_realization
  let A : Data D.s := fun k => k.elim U b
  have hr : RationalInParameter P A := by rintro (_|i);exact hu;exact hb i
  exact ⟨A,hr,hlog,H,hstep,he⟩

/-- The original variation has arbitrary rank. Only the rank of
its moving Lie system and the filtration indices in the chosen
basis are fixed. -/
structure Source (z : Space P) (a : Fin r → ℤ) (A : Data r) where
  rank : ℕ
  V : Variation (model P) rank
  split : V.MonodromySplit (smooth P) z
  size : split.s = r
  indices : Fin split.s → ℤ
  coeff : Data split.s
  realized : Presents split indices coeff
  sameIndices : HEq indices a
  sameCoeff : HEq coeff A

def Presents.source {b : Fin D.s → ℤ} {U : Data D.s} (h : Presents D b U) : Source z b U :=
  ⟨n,V,D,rfl,b,U,h,HEq.rfl,HEq.rfl⟩

theorem Source.iso (S : Source z a A) (T : Source z a B)
    (h : S.split.movingCharacter = T.split.movingCharacter) : Iso P a A B := by
  obtain ⟨_,hu,H,hH,hH'⟩ := S.realized
  obtain ⟨_,hw,L,hL,hL'⟩ := T.realized
  obtain ⟨f,g,hf,hg,hr,hr',hi⟩ := exists_regular_filtered_lie_iso S.split T.split H L hu hw h
  apply transfer S.size T.size S.sameIndices T.sameIndices S.sameCoeff T.sameCoeff f g hf hg hr hr'
  simpa only [hH,hL,hH',hL'] using hi

end FilteredLine
end
end ZilberPink.Fuchsian
