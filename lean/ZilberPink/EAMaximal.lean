import ZilberPink.AVVariation
import ZilberPink.Order
import ZilberPink.PeriodZero

/-!
# A maximal subsystem of period rank zero

Maximality is relative to a specified space in one common
marking. A locally constant period does not require trivial
monodromy or a zero-dimensional Mumford–Tate domain.
-/

namespace ZilberPink.Coordinates

open Set Module

variable {r s : ℕ}

namespace IntegralEmbedding

def empty (r : ℕ) : IntegralEmbedding r 0 where
  entry := 0
  retract := 0
  left_inv := by ext i; exact Fin.elim0 i

theorem space_eq_bot_iff (E : IntegralEmbedding r s) : E.space = ⊥ ↔ s = 0 := by
  have he : finrank ℂ E.space = s := by
    rw [space, LinearMap.finrank_range_of_inj E.injective, finrank_pi, Fintype.card_fin]
  rw [← Submodule.finrank_eq_zero, he]

end IntegralEmbedding

namespace Variation

variable {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n} (V : Variation M r)

def emptySubsystem (hw : V.weight = 0) : V.Subsystem (IntegralEmbedding.empty r) where
  weight := hw
  label := Fin.elim0
  H _ _ := 1
  basis _ _ _ := by simp
  compatible _ _ _ _ _ := by ext i j; exact Fin.elim0 j
  invariant _ _ _ _ _ := by
    rw [(IntegralEmbedding.empty _).space_eq_bot_iff.mpr rfl]
    rintro v rfl
    exact Matrix.mulVec_zero _

variable [IrreducibleSpace X]

/-- No nonzero period-rank-zero integral subsystem in these
markings. This is a test on the given variation only. -/
def NoFixedSubsystem : Prop :=
  ∀ (s : ℕ) (E : IntegralEmbedding r s) (D : V.Subsystem E), D.variation.data.p (whole X) = 0 → s = 0

def fixedSpaces (U : Submodule ℂ (Vec r)) : Set (Submodule ℂ (Vec r)) :=
  {W | W ≤ U ∧ ∃ (s : ℕ) (E : IntegralEmbedding r s) (D : V.Subsystem E),
    E.space = W ∧ D.variation.data.p (whole X) = 0}

theorem exists_maximal_fixed (hw : V.weight = 0) (U : Submodule ℂ (Vec r)) :
    (maximalMembers (V.fixedSpaces U)).Nonempty := by
  have h : ⊥ ∈ V.fixedSpaces U := by
    refine ⟨bot_le, 0, _, V.emptySubsystem hw, (IntegralEmbedding.empty _).space_eq_bot_iff.mpr rfl, ?_⟩
    change (maxRank 0 _ : ℤ) = 0
    simp [maxRank]
  let d := fun W : Submodule ℂ (Vec r) => (finrank ℂ W : ℤ)
  obtain ⟨W, hm, _⟩ := exists_maximal_above d (V.fixedSpaces U) (d U)
    (fun _ hW => Int.ofNat_le.mpr (Submodule.finrank_mono hW.1))
    (fun _ _ _ _ hlt => Int.ofNat_lt.mpr (Submodule.finrank_lt_finrank_of_lt hlt)) h
  exact ⟨W, hm⟩

end Variation
end ZilberPink.Coordinates
