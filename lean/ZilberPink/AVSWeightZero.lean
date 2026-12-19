import ZilberPink.AVSPurity

/-!
# Absolute weight zero for the square

For a pair of group elements, assume algebraicity
and absolute value one under every complex embedding
for the eigenvalues of both moving actions. These
properties pass to the square. This is a conditional
statement about individual matrices.
-/

namespace ZilberPink.Arithmetic

private theorem exists_complex_embedding (F L : Type*) [Field F] [Field L] [Algebra F L] [Algebra F ℂ] :
    Nonempty (algebraicClosure F L →+* ℂ) :=
  ⟨(IsAlgClosed.lift : algebraicClosure F L →ₐ[F] ℂ).toRingHom⟩

variable (L : Type*) [Field L] [CharZero L]

def absoluteWeightZero : Set L :=
  {x | ∃ a : algebraicClosure ℚ L, a.val = x ∧ ∀ φ : algebraicClosure ℚ L →+* ℂ, ‖φ a‖ = 1}

theorem absoluteWeightZero_algebraic {x : L} (h : x ∈ absoluteWeightZero L) : IsAlgebraic ℚ x := by
  obtain ⟨a, rfl, _⟩ := h
  exact mem_algebraicClosure_iff.mp a.property

theorem absoluteWeightZero_ne_zero {x : L} (h : x ∈ absoluteWeightZero L) : x ≠ 0 := by
  obtain ⟨a, rfl, ha⟩ := h
  obtain ⟨φ⟩ := exists_complex_embedding ℚ L
  intro he
  have hv : a = 0 := Subtype.ext he
  have hh := ha φ
  rw [hv, map_zero, norm_zero] at hh
  exact zero_ne_one hh

theorem absoluteWeightZero_div {x y : L} (hx : x ∈ absoluteWeightZero L)
    (hy : y ∈ absoluteWeightZero L) : x / y ∈ absoluteWeightZero L := by
  obtain ⟨a,rfl,ha⟩ := hx
  obtain ⟨b,rfl,hb⟩ := hy
  exact ⟨a/b,rfl,fun φ => by rw [map_div₀, norm_div, ha, hb, div_one]⟩

end ZilberPink.Arithmetic

namespace ZilberPink.Coordinates.Variation.MonodromySplit

open Set Arithmetic EndHodge Module.End

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
    {M : ProjectiveModel X n} {V : Variation M r} {hs : M.Smooth} {z : X}
    {D : V.MonodromySplit hs z} {B : D.moving.variation.SquareSpan z hs}
    {K Γ : Type*} [Field K] [CharZero K] [Group Γ] {N : Subgroup Γ} [N.Normal]
    {σ : N →* Square K D.s} {A : D.AdjointExtension σ}
    (E : D.BettiSquareExtension B A)
    (R : D.moving.variation.monodromyGroup z → Square ℤ D.s)
    (hR : ∀ j, (R j).map (Int.castRingHom ℂ) = j.val.l)
    (hl : range (fun j => (R j).map (Int.castRingHom K)) ⊆ range σ)
    {L : Type*} [Field L] [CharZero L] [IsAlgClosed L] (f : K →+* L)

include hR hl

theorem BettiSquareExtension.absolute_weight_zero (g : fiberPair N)
    (h₁ : ∀ α, HasEigenvalue ((A.matrixAction g.val.1).map f).mulVecLin α → α ∈ absoluteWeightZero L)
    (h₂ : ∀ β, HasEigenvalue ((A.matrixAction g.val.2).map f).mulVecLin β → β ∈ absoluteWeightZero L)
    {c : L} (hc : HasEigenvalue ((E.matrix g).map f).mulVecLin c) : c ∈ absoluteWeightZero L :=
  E.eigenvalue_test R hR hl f g (fun _ ha _ hb _ => absoluteWeightZero_div L hb ha) h₁ h₂ hc

end ZilberPink.Coordinates.Variation.MonodromySplit
