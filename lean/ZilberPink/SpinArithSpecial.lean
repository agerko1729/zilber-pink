import ZilberPink.SpinArithDrop
import ZilberPink.SpinSweepRanks
import ZilberPink.SpinFieldLowRank

/-!
# Fields of definition for moving adjoints with rational ternary ideals
-/

namespace ZilberPink.Fuchsian.SpinSquare.Permuted

open Module Matrix Coordinates Set Function Filter
open scoped Topology
noncomputable section

open AffineLine
variable {P : Finset ℂ} {r : ℕ} {V : Variation (model P) r}
    {z : Space P} (D : V.MonodromySplit (smooth P) z) (J : LieIdeal ℂ (D.movingLie ℂ))

open scoped Matrix.Norms.Frobenius
open PlaneVariation Infinitesimal
variable {δ : ArithmeticDerivation} {i : Space P} {x : ℂ}

variable (hp : ∀ t ∈ P, IsAlgebraic ℚ t) (h : TernaryIdeals D)
include hp h

theorem algebraic_of_ternary_drop
    (hd : D.moving.variation.pointOrbitRank i < D.moving.variation.data.a (whole _)) :
    IsAlgebraic ℚ (coord i) := by
  obtain ⟨_,K,hK⟩ := exists_ternary_blocks D h
  exact (arithFrame_of_ternary D hp h).some.algebraic_of_drop K hK hd

theorem moving_specials : D.moving.variation.ArithmeticSpecials (B:=ClosedFamily.plane P) := by
  let W := D.moving.variation
  intro Y hY
  by_cases he : Y = whole (Space P)
  · rw [he]
    exact (model P).definedOverAlgebraics_univ
  obtain ⟨x,rfl⟩ := eq_point_of_lt_curve ((model P).height_lt_top _) (sdim_whole P).le he
  have hl := W.domain_lt_of_special_smooth (smooth P) hY (lt_of_le_of_ne (le_whole _) he)
  rw [W.domain_point] at hl
  exact (singleton_defined_iff (stable_of_algebraic hp) x).mpr (algebraic_of_ternary_drop D hp h hl)

theorem represented_specials {s : ℕ} {U : Variation (model P) s} (hq : V.LocalHodgeRepresentation U)
    (hw : U.weight = 0) (hf : U.FullMonodromyLie (smooth P) i) :
    U.ArithmeticSpecials (B:=ClosedFamily.plane P) := by
  let A : WeightedVariation (ClosedFamily.plane P).M V.weight := ⟨r,V,rfl⟩
  exact (SpinSweep.Preserves.joint (B:=ClosedFamily.plane P) (U:=A) D).full_specials D.zero hq hw hf
    (moving_specials D hp h)

theorem full_specials (hw : V.weight = 0) (hf : V.FullMonodromyLie (smooth P) i) :
    V.ArithmeticSpecials (B:=ClosedFamily.plane P) :=
  represented_specials D hp h (.refl V) hw hf

theorem filling_specials (hf : V.data.a (whole (Space P)) ≤ V.data.p (whole (Space P))) :
    V.ArithmeticSpecials (B:=ClosedFamily.plane P) := by
  let A : WeightedVariation (ClosedFamily.plane P).M V.weight := ⟨r,V,rfl⟩
  exact (SpinSweep.Preserves.moving (B:=ClosedFamily.plane P) (U:=A) D hf).specials (moving_specials D hp h)

end
end ZilberPink.Fuchsian.SpinSquare.Permuted
