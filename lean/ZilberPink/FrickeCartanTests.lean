import ZilberPink.FrickeCartanDimension
import ZilberPink.FrickeSpinArithmetic
import ZilberPink.MLLieSemisimple

/-!
# Reducing connection tests to actual moving adjoints of specified ranks
-/

namespace ZilberPink

open Coordinates AffineLine Set Module
noncomputable section

namespace Coordinates.Variation

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}

theorem monodromy_dimensions (V : Variation M r) (hs : M.Smooth) (x : X) :
    V.monodromyDimension x ≤ 3 ∨ V.monodromyDimension x = 6 ∨ 8 ≤ V.monodromyDimension x := by
  letI := V.isSemisimple_monodromyLie hs x
  exact Fuchsian.FrickeCartan.dimensions (V.monodromyLie x)

end Coordinates.Variation

namespace Fuchsian

local notation "P" => Fricke.points

theorem ArithmeticConnection.three_point_small_monodromy {r : ℕ} (V : Variation (model P) r) (x : Space P)
    (h : V.monodromyDimension x ≤ 5) : ArithmeticConnection V := by
  obtain ⟨D⟩ := V.exists_monodromySplit_smooth (smooth P) x
  apply (ArithmeticConnection.iff_moving D algebraic_zero_one).mpr
  apply ArithmeticConnection.three_point_le_three
  rw [D.rank_eq]
  have := V.monodromy_dimensions (smooth P) x
  omega

/-- The list contains only moving adjoints themselves, even after choosing
finitely many representatives by the character of the local system. -/
def ThreePointMovingTest {r : ℕ} (x : Space P) (W : Variation (model P) r) : Prop :=
  (r = 6 ∨ 8 ≤ r) ∧ W.weight = 0 ∧ W.FullMonodromyLie (smooth P) x ∧
    W.data.p (whole (Space P)) = 1 ∧
    ∃ (s : ℕ) (V : Variation (model P) s) (D : V.MonodromySplit (smooth P) x),
      D.s = r ∧ HEq D.moving.variation W

theorem exists_threePointConnection_moving_tests (x : Space P) :
    ∃ L : ∀ r, Finset (Variation (model P) r),
      (∀ r W, W ∈ L r → ThreePointMovingTest x W) ∧
      (ThreePointConnections ↔ ∀ r W, W ∈ L r → ArithmeticConnection W) := by
  classical
  let e := Homeomorph.refl (model P).Points
  let w := (model P).point x
  obtain ⟨S,hs,hg⟩ := (model P).finite_alphabet (smooth P) w
  choose L hL hr using fun r => TraceBound.finite_representatives (smooth P) e w r hs hg
    {W : Variation (model P) r | ThreePointMovingTest x W}
  refine ⟨L,fun r W h => hL r h,?_,?_⟩
  · exact fun h r W hW => h ⟨r,W,(hL r hW).2.1⟩
  intro h U
  obtain ⟨D⟩ := U.V.exists_monodromySplit_smooth (smooth P) x
  let W := D.moving.variation
  apply (ArithmeticConnection.iff_moving D algebraic_zero_one).mpr
  by_cases hl : D.s ≤ 3
  · exact .three_point_le_three W hl
  by_cases hp : W.data.p (whole (Space P)) = 0
  · exact .of_period_zero algebraic_zero_one hp
  have hz : 0 ≤ W.data.p (whole (Space P)) := Int.natCast_nonneg _
  have hd : W.data.p (whole (Space P)) ≤ 1 := (W.period_le_sdim _).trans_eq (sdim_whole P)
  have hm := U.V.monodromy_dimensions (smooth P) x
  rw [← D.rank_eq] at hm
  have ho : W.data.p (whole (Space P)) = 1 := by omega
  have ht : ThreePointMovingTest x W :=
    ⟨hm.resolve_left hl,rfl,D.fullLie,ho,U.r,U.V,D,rfl,HEq.rfl⟩
  obtain ⟨V,hv,he⟩ := hr D.s W ht
  obtain ⟨T⟩ := W.rationalIso_of_pointed V e w (smooth P) he
  exact Legendre.ModularDescent.arithmetic_of_flat algebraic_zero_one (h D.s V hv) T.change T.flat

end Fuchsian
end
end ZilberPink
