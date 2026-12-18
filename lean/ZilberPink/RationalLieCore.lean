import ZilberPink.RationalLieSpace

/-!
# An invariant subspace inside a complex Lie subspace

Intersect the inverse images under all field automorphisms. This
preserves closure under brackets and retains the Lie algebra of
every rational group whose Lie algebra was contained in the
original space. Thus the original space need not be rational.
-/

namespace ZilberPink.Coordinates

variable {r : ℕ} (R : Submodule ℂ (Mat r))

/-- Largest automorphism-invariant subspace inside R. -/
def rationalCore : Submodule ℂ (Mat r) where
  carrier := {X | ∀ σ : ℂ ≃+* ℂ, X.map σ ∈ R}
  zero_mem' := by intro σ; simp
  add_mem' := by
    intro X Y hx hy σ
    rw [Matrix.map_add σ (map_add σ)]
    exact R.add_mem (hx σ) (hy σ)
  smul_mem' := by
    intro a X hx σ
    have he : (a • X).map σ = σ a • X.map σ := by
      ext i j
      exact map_mul σ a (X i j)
    rw [he]
    exact R.smul_mem _ (hx σ)

theorem rationalCore_le : rationalCore R ≤ R := fun _ h => h (RingEquiv.refl ℂ)

theorem map_mem_rationalCore (σ : ℂ ≃+* ℂ) (X : Mat r) (hx : X ∈ rationalCore R) :
    X.map σ ∈ rationalCore R :=
  fun τ => hx (σ.trans τ)

theorem bracket_mem_rationalCore (hR : ∀ X ∈ R, ∀ Y ∈ R, X * Y - Y * X ∈ R) :
    ∀ X ∈ rationalCore R, ∀ Y ∈ rationalCore R, X * Y - Y * X ∈ rationalCore R := by
  intro X hx Y hy σ
  change σ.mapMatrix (X * Y - Y * X) ∈ R
  rw [map_sub, map_mul, map_mul]
  exact hR _ (hx σ) _ (hy σ)

theorem RationalGroup.lieSpace_le_rationalCore {G : Set (Mat r)} (hG : RationalGroup G)
    (h : lieSpace hG ≤ R) : lieSpace hG ≤ rationalCore R :=
  fun _ hx σ => h (hG.map_mem_lie σ hx)

end ZilberPink.Coordinates
