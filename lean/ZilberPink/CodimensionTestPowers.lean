import ZilberPink.CodimensionTestFinite
import ZilberPink.ShortPowerCriterion

/-!
# The test on one power and optimal members of bounded codimension
-/

namespace ZilberPink.Coordinates.CodimensionTest

open Set ShortPower ModelObj WeightedVariation
noncomputable section
variable {A B : ModelObj} {r d : ℕ} {w : ℤ} {V : WeightedVariation A.M w} {W : WeightedVariation B.M w}

theorem finite_of_matches (h : Test d W) (hm : Matches V W) : FiniteOptima V.V d := by
  apply inputs_iff_finite.mp
  apply ShortPower.inputs_iff.mpr
  intro C f hf hd
  let T := pullback hf V
  exact h.finite (V:=T) ((T.V.period_le_sdim _).trans hd) (fun x => hm (f x))

theorem test_iff (d : ℕ) (W : WeightedVariation B.M w) : Test d W ↔
    ∀ (A : ModelObj) (V : WeightedVariation A.M w), Matches V W → FiniteOptima V.V d := by
  refine ⟨fun h _ _ hm => finite_of_matches h hm,fun h => ?_⟩
  let T := origin.joint B W (2 * (d+1))
  exact (h _ T (fun x => ⟨_,x,T.orbitMatch_self x⟩)).inputs

variable (U : Variation A.M r) (Y : Subvariety A.X)

def divisors : Set (Subvariety A.X) :=
  {Z | Z ≤ Y ∧ sdim Y ≤ sdim Z + 1 ∧ U.data.e Z < U.data.e Y}

theorem members_one : members U 1 Y = insert Y (divisors U Y) := by
  ext Z
  constructor
  · rintro ⟨hz,hd⟩
    by_cases he : Z = Y
    · exact Or.inl he
    have h : Z < Y := lt_of_le_of_ne hz.1 he
    exact Or.inr ⟨h.le,hd,hz.2 Y Subset.rfl h⟩
  rintro (h | ⟨hz,hd,he⟩)
  · subst Z
    exact ⟨⟨Subset.rfl,fun _ h hh => (hh.not_ge h).elim⟩,by omega⟩
  refine ⟨⟨hz,?_⟩,hd⟩
  intro C hc hh
  have h : C = Y := by
    by_contra hn
    have h₁ := sdim_strictMono A.smooth.1 (lt_of_le_of_ne (show C ≤ Y from hc) hn)
    have h₂ := sdim_strictMono A.smooth.1 hh
    omega
  rwa [h]

theorem inputs_one_iff_divisors : ShortPower.Inputs 1 U ↔ ∀ Y, (divisors U Y).Finite := by
  rw [inputs_iff_finite]
  simp only [FiniteOptima,members_one,finite_insert]

end
end ZilberPink.Coordinates.CodimensionTest
