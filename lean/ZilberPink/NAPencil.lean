import ZilberPink.FAEnergy

/-!
# Weighted sums of filtration projections

Both opposite cuts are present, as are the two cuts
bounding each Hodge layer. The inequality compares the
holomorphic term with the quadratic change of energy.
-/

namespace ZilberPink.Coordinates.FixedPart

open SplitAnalytic FiniteMonodromy

variable {r : ℕ}

structure Pencil (w : ℤ) (a : Fin r → ℤ) where
  edges : Finset ℤ
  coeff : ℤ → ℝ
  e : ℝ
  e_pos : 0 < e
  flip : ∀ p ∈ edges, w + 1 - p ∈ edges
  covers : ∀ i, a i ∈ edges ∧ a i + 1 ∈ edges

namespace Pencil

variable {w : ℤ} {a : Fin r → ℤ} (D : Pencil w a)

noncomputable def total (Q : Matrix (Fin r) (Fin r) ℚ) (B : Mat r) (v : Vec r) : ℝ :=
  ∑ p ∈ D.edges, D.coeff p * energy w p Q ((projector a B p).mulVec v)

def Good : Prop :=
  ∀ Q B, Polarized w a Q B → ∀ v : Vec r, star v = v → v ≠ 0 →
    0 < D.total Q B v ∧ ∀ g : ℤ → Vec r,
      (∀ p ∈ D.edges, g p ∈ piece a B (p - 1)) → (∃ p ∈ D.edges, g p ≠ 0) →
      (1 + 2 * D.e) * ‖∑ p ∈ D.edges, (D.coeff p : ℂ) * cross w p Q v (g p)‖ ^ 2 <
        4 * D.total Q B v * ∑ p ∈ D.edges, D.coeff p *
          (energy w p Q (star (g (w + 1 - p))) - energy w p Q (g p))

end Pencil
end ZilberPink.Coordinates.FixedPart
