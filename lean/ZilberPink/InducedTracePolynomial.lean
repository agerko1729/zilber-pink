import ZilberPink.PowerTraceTest
import ZilberPink.InducedMatrix

/-!
# Polynomial annihilators on generating translates of a subrepresentation
-/

namespace ZilberPink.Tannakian

open Coordinates Arithmetic Polynomial Set
noncomputable section

variable {G H K : Type} [Group G] [Group H] [Field K] {r s : ℕ}

theorem intertwine_polynomial {A : Square K s} {B : Square K r} {L : Matrix (Fin s) (Fin r) K}
    (he : A * L = L * B) (p : Polynomial K) : aeval A p * L = L * aeval B p := by
  have hp (n : ℕ) : A^n * L = L * B^n := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ,pow_succ,Matrix.mul_assoc,he,← Matrix.mul_assoc,ih,Matrix.mul_assoc]
  induction p using Polynomial.induction_on' with
  | add _ _ h h' => rw [map_add,map_add,Matrix.add_mul,Matrix.mul_add,h,h']
  | monomial n c =>
    rw [aeval_monomial,aeval_monomial,← Algebra.smul_def,← Algebra.smul_def,Matrix.smul_mul,Matrix.mul_smul,hp]

def Generates (ρ : G →* Square K s) (L : Matrix (Fin s) (Fin r) K) : Prop :=
  ∀ A : Square K s, (∀ g, A * (ρ g * L) = 0) → A = 0

theorem Generates.substitute {ρ : G →* Square K s} {L : Matrix (Fin s) (Fin r) K}
    (h : Generates ρ L) (e : MulAut G) : Generates (ρ.comp e.toMonoidHom) L := by
  intro A ha
  refine h A fun g => ?_
  obtain ⟨u,rfl⟩ := e.surjective g
  exact ha u

theorem Generates.of_cosets {ρ : G →* Square K s} {L : Matrix (Fin s) (Fin r) K}
    (h : Generates ρ L) (f : H →* G) (F : CosetFrames f.range) (σ : H →* Square K r)
    (he : ∀ u, ρ (f u) * L = L * σ u) (A : Square K s) (ha : ∀ i, A * (ρ (F.rep i) * L) = 0) :
    A = 0 := by
  refine h A fun g => ?_
  obtain ⟨i,hi⟩ := F.coset.surjective (QuotientGroup.mk g)
  obtain ⟨u,hu⟩ := QuotientGroup.eq.mp ((F.represents i).trans hi)
  have hg : g = F.rep i * f u := by rw [hu,mul_inv_cancel_left]
  rw [hg,map_mul,Matrix.mul_assoc,he,← Matrix.mul_assoc (ρ _),← Matrix.mul_assoc,ha,Matrix.zero_mul]

end
end ZilberPink.Tannakian
