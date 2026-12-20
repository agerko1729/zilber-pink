import ZilberPink.BKUAnchorSimple
import ZilberPink.AYMonodromy

/-!
# Descent from simplicity over the rationals

The integral embedding of a monodromy splitting identifies its
rational moving Lie algebra with the rational matrices in the
complex monodromy Lie algebra. A rational ideal of the latter
is spanned by its rational matrices.
-/

namespace ZilberPink.Coordinates.Variation.MonodromySplit

open Arithmetic EndHodge

noncomputable section

variable {B : ModelObj} {r : ℕ} {V : Variation B.M r} {z : B.X}
    (D : V.MonodromySplit B.smooth z)

private abbrev scalar : Square ℚ r →ₐ[ℚ] Mat r := (Algebra.ofId ℚ ℂ).mapMatrix

private theorem scalar_asMatrix (u : Fin D.s → ℚ) :
    scalar (D.E.asMatrix ℚ u) = D.E.asMatrix ℂ (fun j => (u j : ℂ)) := by
  ext i j
  change ((∑ k, (D.E.entry (Segre.index i j) k : ℚ) * u k : ℚ) : ℂ) =
    ∑ k, (D.E.entry (Segre.index i j) k : ℂ) * (u k : ℂ)
  push_cast
  rfl

private theorem scalar_asVector (X : Square ℚ r) :
    (fun j => ((D.E.asVector ℚ X j) : ℂ)) = D.E.asVector ℂ (scalar X) := by
  ext j
  change ((∑ k, (D.E.retract j k : ℚ) * pack X k : ℚ) : ℂ) =
    ∑ k, (D.E.retract j k : ℂ) * ((pack X k : ℚ) : ℂ)
  push_cast
  rfl

theorem mem_movingLie_rat_iff (X : Square ℚ r) :
    X ∈ D.movingLie ℚ ↔ X.map (algebraMap ℚ ℂ) ∈ lieSpace (V.rational_algebraicMonodromy z) := by
  change X ∈ D.movingLie ℚ ↔ scalar X ∈ V.monodromyLie z
  rw [← D.movingLie_complex]
  constructor
  · rintro ⟨u,rfl⟩
    exact ⟨_,(D.scalar_asMatrix u).symm⟩
  intro h
  refine ⟨D.E.asVector ℚ X,?_⟩
  have he : scalar (D.E.asMatrix ℚ (D.E.asVector ℚ X)) = scalar X := by
    rw [D.scalar_asMatrix,D.scalar_asVector,D.E.asMatrix_asVector ℂ h]
  exact Matrix.ext fun i j => Rat.cast_injective (congrFun (congrFun he i) j)

private theorem le_of_rational_matrices {J K : Submodule ℂ (Mat r)} (hJ : RationalSpace J)
    (h : ∀ X : Square ℚ r, scalar X ∈ J → scalar X ∈ K) : J ≤ K := by
  rw [← FixedSpan.span_fixed J hJ]
  refine Submodule.span_le.mpr ?_
  rintro X ⟨hX,hf⟩
  have hx (i j) : ∃ q : ℚ, (q : ℂ) = X i j :=
    rational_of_fixed (fun σ => congrFun (congrFun (hf σ) i) j)
  choose A hA using hx
  have he : scalar A = X := Matrix.ext hA
  rw [← he] at hX ⊢
  exact h A hX

theorem noProperRationalIdeal_of_simple_rat [LieAlgebra.IsSimple ℚ (D.movingLie ℚ)] :
    NoProperRationalIdeal (lieSpace (V.rational_algebraicMonodromy z)) := by
  intro J hJ hj ht
  let I : LieIdeal ℚ (D.movingLie ℚ) :=
    { toSubmodule := (J.restrictScalars ℚ).comap (scalar.toLinearMap.comp (D.movingLie ℚ).toSubmodule.subtype)
      lie_mem := by
        intro A T hT
        change scalar (A.val * T.val - T.val * A.val) ∈ J
        rw [map_sub,map_mul,map_mul]
        exact ht _ ((D.mem_movingLie_rat_iff _).mp A.property) _ hT }
  rcases LieAlgebra.IsSimple.eq_bot_or_eq_top I with he | he
  · left
    apply bot_unique
    refine le_of_rational_matrices hJ fun A hA => ?_
    let X : D.movingLie ℚ := ⟨A,(D.mem_movingLie_rat_iff _).mpr (hj hA)⟩
    have hx : X ∈ I := hA
    rw [he] at hx
    have ha : A = 0 := congrArg Subtype.val ((LieSubmodule.mem_bot _).mp hx)
    rw [ha,map_zero]
    exact Submodule.zero_mem _
  right
  refine le_antisymm hj (le_of_rational_matrices (GradingLie.rational_lie _) fun A hA => ?_)
  change (⟨A,(D.mem_movingLie_rat_iff _).mpr hA⟩ : D.movingLie ℚ) ∈ I
  rw [he]
  trivial

/-- Rational simplicity suffices without simplicity over the complex numbers. -/
theorem maximal_pathSpecial_defined_of_simple_rat [LieAlgebra.IsSimple ℚ (D.movingLie ℚ)]
    (hb : B.M.StableOverAlgebraics) {Y : Subvariety B.X}
    (hY : Y ∈ maximalMembers (V.pathSpecial \ {whole B.X})) (hp : 0 < V.data.p Y) :
    Chow.DefinedOverAlgebraics B.M.chow (Y : Set B.X) :=
  V.maximal_pathSpecial_defined_of_simple hb D.noProperRationalIdeal_of_simple_rat hY hp

end
end ZilberPink.Coordinates.Variation.MonodromySplit
