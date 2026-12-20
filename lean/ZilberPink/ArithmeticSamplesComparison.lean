import ZilberPink.ArithmeticSamplesAxis
import ZilberPink.PeriodFrozenDrop
import ZilberPink.MOFull

/-!
# Simultaneously preserving orbit rank differences on chosen points
-/

namespace ZilberPink.Coordinates

open Set
noncomputable section
variable {A : ModelObj} {r s : ℕ}

private theorem increment_point {V : Variation A.M r} {W : Variation A.M s}
    (h : V.LocalHodgeQuotient W) {Y : Subvariety A.X} {x : A.X} (hx : x ∈ (Y : Set A.X)) :
    W.data.a Y - W.pointOrbitRank x ≤ V.data.a Y - V.pointOrbitRank x := by
  have hu := h.increment A.smooth (show point x ≤ Y from singleton_subset_iff.mpr hx)
  rw [V.domain_point,W.domain_point] at hu
  omega

namespace WeightedVariation

variable {w : ℤ} (V C : WeightedVariation A.M w) (z : A.X) (T : Set A.X)

theorem exists_comparison_on (hz : C.V.data.p (whole A.X) = 0) :
    ∃ L : List A.X, (∀ x ∈ L, x ∈ T) ∧ L.length ≤ C.V.dimPointLie z ∧
      ∀ x ∈ T, ∀ Y : Subvariety A.X, x ∈ (Y : Set A.X) →
        (V.plus C).V.data.a Y - (V.plus C).V.pointOrbitRank x ≤
          (V.withFrozen L).V.data.a Y - (V.withFrozen L).V.pointOrbitRank x := by
  let K := C.freeze z
  obtain ⟨L,c,hL,hl,_,he,hf⟩ := V.exists_shift_on K z T (fun _ => rfl)
  refine ⟨L,hL,hl,fun x hx Y hy => ?_⟩
  let U := V.withFrozen L
  let P := U.plus K
  have hq : (V.plus K).V.LocalHodgeQuotient (V.plus C).V :=
    quotient_plus (Variation.LocalHodgeQuotient.refl V.V) (C.freeze_quotient_of_period_zero A.smooth hz z)
  refine (increment_point hq hy).trans ((increment_point (V.withFrozen_quotient K L) hy).trans ?_)
  obtain ⟨y,hy',hmax⟩ := (P.V.domain_isGreatest Y).1
  have hY := (U.V.domain_isGreatest Y).2 ⟨y,hy',rfl⟩
  have hh : P.V.pointOrbitRank y - U.V.pointOrbitRank y ≤ c := he y
  have hx' : P.V.pointOrbitRank x - U.V.pointOrbitRank x = c := hf x hx
  change P.V.data.a Y - P.V.pointOrbitRank x ≤ U.V.data.a Y - U.V.pointOrbitRank x
  rw [← hmax]
  omega

end WeightedVariation

namespace Variation.MonodromySplit

variable {V : Variation A.M r} {z : A.X} (D : V.MonodromySplit A.smooth z) (T : Set A.X)

/-- Freeze only points of `T`, independently of the input. The moving
system with these samples preserves all strict point drops in `T`. -/
theorem exists_samples_on :
    ∃ L : List A.X, (∀ x ∈ L, x ∈ T) ∧ L.length ≤ D.fixed.variation.dimPointLie z ∧
      ∀ x ∈ T, ∀ Y : Subvariety A.X, x ∈ (Y : Set A.X) → V.data.a Y - V.pointOrbitRank x ≤
        (D.moving.weighted.withFrozen L).V.data.a Y - (D.moving.weighted.withFrozen L).V.pointOrbitRank x := by
  obtain ⟨L,hL,hl,he⟩ := D.moving.weighted.exists_comparison_on D.fixed.weighted z T D.zero
  refine ⟨L,hL,hl,fun x hx Y hy => ?_⟩
  rw [← V.domain_point x,← D.orbit (point x),D.joint.V.domain_point x,← D.orbit Y]
  exact he x hx Y hy

end Variation.MonodromySplit
end
end ZilberPink.Coordinates
