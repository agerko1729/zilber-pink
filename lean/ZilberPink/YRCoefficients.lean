import ZilberPink.YRCommutant
import ZilberPink.YRBlocks

/-!
# Paired detection with finitely many coefficient blocks

The projections and integral reference actions come
from the Betti square alone. The suspension diagram
with its monodromy and filtration properties remains
an input for each simple block.
-/

namespace ZilberPink.Coordinates.Variation.SquareSpan

open Set PairedFlags

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
    {M : ProjectiveModel X n} {V : Variation M r} {z : X} {hs : M.Smooth}
    (B : V.SquareSpan z hs)

structure Coefficients where
  k : ℕ
  S : Fin k → Mat B.s
  independent : LinearIndependent ℂ S
  span : Submodule.span ℂ (range S) = B.commutantSpace
  integral : ∀ i, FixedSpan.Integral (S i)
  P : B.Blocks → Module.End ℂ (Vec B.s)
  commutes : ∀ i, B.CommutesLoops (P i)
  image : ∀ i, (P i).range = i.val
  nonzero : ∀ i, P i B.seed ≠ 0
  idempotent : ∀ i, P i * P i = P i

theorem exists_coefficients : Nonempty B.Coefficients := by
  obtain ⟨k,S,h₁,h₂,h₃⟩ := B.commutantSpace_basis
  obtain ⟨P,_,h⟩ := B.exists_simple_projections
  exact ⟨⟨k,S,h₁,h₂,h₃,P,fun i => (h i).1,fun i => (h i).2.1,
    fun i => (h i).2.2.1,fun i => (h i).2.2.2⟩⟩

variable {B} (F : B.Coefficients)

abbrev Coefficients.Suspension :=
  (i : B.Blocks) → SuspensionBlock B.s (F.P i).range (F.P i B.seed)

theorem Coefficients.unique (C : F.Suspension) {D₁ D₂ B₁ B₂ : Vec B.s ≃ₗ[ℂ] Vec B.s}
    (h₀ : B₁ B.seed = B₂ B.seed)
    (hcoeff : ∀ i, B₁.conj (F.S i).mulVecLin = B₂.conj (F.S i).mulVecLin)
    (A : ∀ i, (C i).IsoPair D₁ D₂ B₁ B₂) : D₁ = D₂ :=
  B.paired_uniqueness_of_basis F.S F.span F.P (by simp only [F.image,B.span_blocks]) F.commutes
    (fun i _ => C i) h₀ hcoeff (fun i _ => A i)

end ZilberPink.Coordinates.Variation.SquareSpan
