import ZilberPink.WeilResidueAlgebra

/-!
# Equality of integral matrix characters modulo a homomorphism

The short word cutoff is twice the square of the rank.
The statement needs neither semisimplicity nor loss of precision.
-/

namespace ZilberPink.Trace.ShortWords

open Set Module

variable {R K G : Type} [CommRing R] [IsLocalRing R] [IsDomain R] [IsPrincipalIdealRing R]
    [CommRing K] [Monoid G] {r : ℕ}

theorem trace_eq_mod (f : R →+* K) (ρ σ : G →* Matrix (Fin r) (Fin r) R)
    {S : Set G} (hg : Submonoid.closure S = ⊤)
    (he : ∀ g ∈ Energy.tests S (2*r^2), f (ρ g).trace = f (σ g).trace) (g : G) :
    f (ρ g).trace = f (σ g).trace := by
  let A := Matrix (Fin r) (Fin r) R
  let τ : G →* A × A := ρ.prod σ
  have hd : finrank R (A × A) = 2*r^2 := by
    unfold A
    rw [Module.finrank_prod,Module.finrank_matrix]
    simp only [Fintype.card_fin,Module.finrank_self,mul_one]
    ring
  have h (z : A × A) (hz : z ∈ Submodule.span R (τ '' Energy.tests S (2*r^2))) :
      f (Matrix.trace z.1) = f (Matrix.trace z.2) := by
    induction hz using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a,ha,rfl⟩ := hx
      exact he a ha
    | zero => rfl
    | add x y hx hy ihx ihy =>
      change f (Matrix.trace (x.1 + y.1)) = f (Matrix.trace (x.2 + y.2))
      rw [Matrix.trace_add,Matrix.trace_add,map_add,map_add,ihx,ihy]
    | smul t x hx ih =>
      change f (Matrix.trace (t • x.1)) = f (Matrix.trace (t • x.2))
      rw [Matrix.trace_smul,Matrix.trace_smul,smul_eq_mul,smul_eq_mul,map_mul,map_mul,ih]
  apply h (τ g)
  rw [← hd]
  exact mem_span_tests τ hg g

end ZilberPink.Trace.ShortWords
