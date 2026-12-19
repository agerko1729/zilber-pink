import ZilberPink.AVSEigenvalue
import ZilberPink.AVSScalarExtension

/-!
# The eigenvalues of each pair on the square

Over an algebraically closed coefficient extension they
are ratios of eigenvalues of the two moving matrices.
Weight-zero conditions stable under quotients thus pass
to the square, when supplied for both factors.
-/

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

omit [CharZero K] [CharZero L] [IsAlgClosed L] in
private theorem eigen_ne_zero {G : Type*} [Group G] {m : ℕ} (P : G →* Square K m) (g : G)
    {μ : L} (h : HasEigenvalue ((P g).map f).mulVecLin μ) : μ ≠ 0 := by
  obtain ⟨x,hx⟩ := h.exists_hasEigenvector
  intro e
  have he := hx.apply_eq_smul
  rw [e, zero_smul] at he
  change ((P g).map f).mulVec x = 0 at he
  have ht := congrArg ((P g⁻¹).map f).mulVec he
  rw [Matrix.mulVec_mulVec, ← Matrix.map_mul, ← map_mul, inv_mul_cancel, map_one,
    Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mulVec, Matrix.mulVec_zero] at ht
  exact hx.2 ht

include hR hl

theorem BettiSquareExtension.eigenvalue_ratio (g : fiberPair N) {c : L}
    (hc : HasEigenvalue ((E.matrix g).map f).mulVecLin c) :
    ∃ α β : L, HasEigenvalue ((A.matrixAction g.val.1).map f).mulVecLin α ∧
      HasEigenvalue ((A.matrixAction g.val.2).map f).mulVecLin β ∧ α ≠ 0 ∧ β ≠ 0 ∧ c = β / α := by
  obtain ⟨x,hx⟩ := hc.exists_hasEigenvector
  let T := B.decodeField L x
  have hn : T ≠ 0 := by
    intro h
    have he := B.encodeField_decodeField L R hR x
    change B.encodeField L T = x at he
    rw [h,map_zero] at he
    exact hx.2 he.symm
  let P := (A.matrixAction g.val.1).map f
  let Q := (A.matrixAction g.val.2).map f
  let U := (A.matrixAction g.val.1⁻¹).map f
  have hi : U * P = 1 := by
    dsimp only [U,P]
    rw [← Matrix.map_mul, ← map_mul, inv_mul_cancel, map_one, Matrix.map_one _ (map_zero _) (map_one _)]
  have he : Q * T * U = c • T := by
    have hh := E.decode_intertwine_map R hR hl f g x
    have hv : ((E.matrix g).map f).mulVec x = c • x := hx.apply_eq_smul
    rw [hv,map_smul] at hh
    exact hh.symm
  have ht : Q * T = c • (T * P) := by
    rw [← smul_mul_assoc, ← he, mul_assoc, hi, mul_one]
  obtain ⟨a,ha,hb⟩ := scaled_intertwiner_eigenvalue P Q T (eigen_ne_zero f E.matrix g hc) hn ht
  have h₁ := eigen_ne_zero f A.matrixAction g.val.1 ha
  have h₂ := eigen_ne_zero f A.matrixAction g.val.2 hb
  exact ⟨a,c*a,ha,hb,h₁,h₂,(mul_div_cancel_right₀ c h₁).symm⟩

theorem BettiSquareExtension.eigenvalue_test (g : fiberPair N) {U : Set L}
    (hu : ∀ a ∈ U, ∀ b ∈ U, a ≠ 0 → b / a ∈ U)
    (h₁ : ∀ α, HasEigenvalue ((A.matrixAction g.val.1).map f).mulVecLin α → α ∈ U)
    (h₂ : ∀ β, HasEigenvalue ((A.matrixAction g.val.2).map f).mulVecLin β → β ∈ U)
    {c : L} (hc : HasEigenvalue ((E.matrix g).map f).mulVecLin c) : c ∈ U := by
  obtain ⟨a,b,ha,hb,hn,_,rfl⟩ := E.eigenvalue_ratio R hR hl f g hc
  exact hu a (h₁ a ha) b (h₂ b hb) hn

end ZilberPink.Coordinates.Variation.MonodromySplit
