import ZilberPink.SpreadSubtrace
import ZilberPink.SpreadIsometry
import ZilberPink.InducedLattice

/-!
# Integral realization of moving Betti monodromy

A moving system has finite trace orbit precisely when
it embeds along the fiber in an integral representation
of the full classical fundamental group. A complex
representation and a complex inclusion already suffice
for necessity. These tests involve no Hodge filtration
on the total space.
-/

namespace ZilberPink.Coordinates.FaithfulSpread

open Set Function Arithmetic
noncomputable section

variable {A : ModelObj} {z : A.X} (D : FaithfulSpread A z) {r : ℕ} (V : Variation A.M r)

def HasComplexInclusion : Prop :=
  ∃ (s : ℕ) (ρ : D.total →* Square ℂ s) (X : Matrix (Fin s) (Fin r) ℂ),
    Injective X.mulVec ∧ ∀ g, ρ (D.toPointedSpread.fiberLoops g) * X = X * V.piMatrices (A.M.point z) g

def HasIntegralInclusion : Prop :=
  ∃ (s : ℕ) (ρ : D.total →* Square ℤ s) (X : Matrix (Fin s) (Fin r) ℤ),
    Injective (X.map (Int.castRingHom ℂ)).mulVec ∧
      ∀ g, ρ (D.toPointedSpread.fiberLoops g) * X = X * V.integerPiMatrices z g

theorem complex_of_integral_inclusion (h : D.HasIntegralInclusion V) : D.HasComplexInclusion V := by
  obtain ⟨s,ρ,X,hi,he⟩ := h
  let S := (Int.castRingHom ℂ).mapMatrix.toMonoidHom.comp ρ
  refine ⟨s,S,X.map (Int.castRingHom ℂ),hi,fun g => ?_⟩
  change (ρ (D.toPointedSpread.fiberLoops g)).map (Int.castRingHom ℂ) * X.map (Int.castRingHom ℂ) = _
  rw [← V.integerPiMatrices_cast,← Matrix.map_mul,he,Matrix.map_mul]

theorem finite_of_complex_inclusion (h : D.HasComplexInclusion V) : D.FiniteTraceOrbit V :=
  let ⟨_,ρ,X,hi,he⟩ := h
  D.finite_of_total V ρ X hi he

variable {V} (E : V.MonodromySplit A.smooth z)

variable {D E} in
theorem MovingLift.induced_inclusion (L : D.MovingLift E) (F : CosetFrames L.H) :
    ∃ T : Matrix (Fin (F.q*E.s)) (Fin E.s) ℤ, Injective (T.map (Int.castRingHom ℂ)).mulVec ∧
      ∀ g : A.M.Loops z, F.induce L.marking.σ (D.toPointedSpread.fiberLoops g) * T =
        T * E.moving.variation.integerPiMatrices z g := by
  obtain ⟨T,hi,h⟩ := F.integral_inclusion L.marking
  refine ⟨T,hi,fun g => ?_⟩
  let v := D.splitExact.kernelEquiv g
  let u : D.geometric.subgroupOf L.H := ⟨⟨v.val,L.contains v.property⟩,v.property⟩
  have ht := h u.val
  rw [L.extension.matrixAction_restricts] at ht
  change (F.induce L.marking.σ (D.toPointedSpread.fiberLoops g)).map (Int.castRingHom ℂ) *
    T.map (Int.castRingHom ℂ) = T.map (Int.castRingHom ℂ) *
    (D.rational E.moving.variation (D.splitExact.kernelEquiv g)).map (algebraMap ℚ ℂ) at ht
  apply Matrix.map_injective (f := Int.castRingHom ℂ) Int.cast_injective
  dsimp only
  rw [Matrix.map_mul,Matrix.map_mul,E.moving.variation.integerPiMatrices_cast,ht,D.rational_loop]

theorem finite_iff_integral_inclusion : D.FiniteTraceOrbit E.moving.variation ↔ D.HasIntegralInclusion E.moving.variation := by
  constructor
  · intro h
    obtain ⟨L⟩ := (D.finite_iff_movingLift E).mp h
    letI := L.finite
    obtain ⟨F⟩ := exists_cosetFrames L.H
    obtain ⟨T,hi,he⟩ := L.induced_inclusion F
    exact ⟨_,F.induce L.marking.σ,T,hi,he⟩
  exact fun h => D.finite_of_complex_inclusion _ (D.complex_of_integral_inclusion _ h)

theorem finite_iff_complex_inclusion : D.FiniteTraceOrbit E.moving.variation ↔ D.HasComplexInclusion E.moving.variation :=
  ⟨fun h => D.complex_of_integral_inclusion _ ((D.finite_iff_integral_inclusion E).mp h),D.finite_of_complex_inclusion _⟩

end
end ZilberPink.Coordinates.FaithfulSpread
