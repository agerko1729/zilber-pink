import ZilberPink.RecordPolynomial

/-!
# Recording a closed input by fixed values of rational polynomials
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

namespace AffinePrincipal.Incidence

open PrimeChart MvPolynomial
variable {d n : ℕ}

def read (g : Fin d → RatPol n) (u : Vec n) : Vec d := fun i => value u (g i)
def write (h : Fin n → Pol d) (v : Vec d) : Vec n := fun j => eval v (h j)

/-- The lift uses complex coefficients. Projection and the scalar
functions with prescribed values use only rational coefficients. -/
structure Recording (p : Pol d) (hp : p ≠ 0) (Y : Subvariety (obj p hp).X) where
  dim : ℕ
  J : Type
  finite : Fintype J
  proj : Fin d → RatPol dim
  lift : Fin dim → Pol d
  scalar : J → RatPol dim
  target : J → ℂ
  left : ∀ v, read proj (write lift v) = v
  eqn : ∀ x : (obj p hp).X,
    x ∈ (Y : Set (obj p hp).X) ↔ ∀ j, value (write lift (back p x).val) (scalar j) = target j
  right : ∀ u, (∀ j, value u (scalar j) = target j) → write lift (read proj u) = u
  good : ∃ x ∈ (Y : Set (obj p hp).X), ∀ i, write lift (back p x).val i ∈ Legendre.Translates.good

attribute [instance] Recording.finite

theorem shift_good (x : ℂ) : ∃ t : ℕ, x + t ∈ Legendre.Translates.good := by
  obtain ⟨t,ht⟩ := exists_nat_gt (1 - x.re)
  refine ⟨t,fun i => ?_⟩
  have h : 1 < (Legendre.Translates.shift (x+t) i).re := by
    simp only [Legendre.Translates.shift,Complex.add_re,Complex.natCast_re]
    have hn : (0 : ℝ) ≤ i.val := Nat.cast_nonneg _
    linarith
  constructor <;> intro he <;> rw [he] at h <;> norm_num at h

end AffinePrincipal.Incidence
end
end ZilberPink.Coordinates
