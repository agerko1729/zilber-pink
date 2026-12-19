import ZilberPink.YRUniqueness
import ZilberPink.IntegralSpan

/-!
# Finitely many integral reference actions

It suffices to compare the two reference maps on an
integral list spanning the loop commutant over the
complex numbers. The list is fixed before choosing
the coefficient blocks or the comparison maps.
-/

namespace ZilberPink.Coordinates.Variation.SquareSpan

open Set PairedFlags

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
    {M : ProjectiveModel X n} {V : Variation M r} {z : X} {hs : M.Smooth}
    (B : V.SquareSpan z hs)

def commutantSpace : Submodule ℂ (Mat B.s) where
  carrier := {T | B.Intertwines T}
  zero_mem' := fun _ => Commute.zero_left _
  add_mem' hx hy := fun γ => (hx γ).add_left (hy γ)
  smul_mem' a _ hx := fun γ => (hx γ).smul_left a

theorem commutantSpace_basis : ∃ k, ∃ S : Fin k → Mat B.s, LinearIndependent ℂ S ∧
    Submodule.span ℂ (range S) = B.commutantSpace ∧ ∀ i, FixedSpan.Integral (S i) := by
  refine FixedSpan.integral_basis B.commutantSpace fun σ T hT γ => ?_
  have h := congrArg (fun A : Mat B.s => A.map σ) (hT γ).eq
  simpa only [Matrix.map_mul, RationalChange.map_l_aut] using h

theorem matrix_mem_commutantSpace {P : Module.End ℂ (Vec B.s)} (hp : B.CommutesLoops P) :
    LinearMap.toMatrix' P ∈ B.commutantSpace := by
  intro γ
  apply Matrix.ext_iff_mulVec.mpr
  intro v
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec]
  exact hp γ v

theorem paired_uniqueness_of_basis {k : ℕ} (S : Fin k → Mat B.s)
    (hS : Submodule.span ℂ (range S) = B.commutantSpace)
    {I : Type*} (P : I → Module.End ℂ (Vec B.s))
    (hspan : (⨆ i, (P i).range) = ⊤) (hp : ∀ i, B.CommutesLoops (P i))
    (C : ∀ i, P i ≠ 0 → SuspensionBlock B.s (P i).range (P i B.seed))
    {D₁ D₂ B₁ B₂ : Vec B.s ≃ₗ[ℂ] Vec B.s} (h₀ : B₁ B.seed = B₂ B.seed)
    (hcoeff : ∀ i, B₁.conj (S i).mulVecLin = B₂.conj (S i).mulVecLin)
    (A : ∀ i h, (C i h).IsoPair D₁ D₂ B₁ B₂) : D₁ = D₂ := by
  let L : Mat B.s →ₗ[ℂ] Module.End ℂ (Vec B.s) := (B₁.conj.toLinearMap - B₂.conj.toLinearMap).comp Matrix.toLinAlgEquiv'.toLinearEquiv.toLinearMap
  have hj : B.commutantSpace ≤ L.ker := by
    rw [← hS]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i,rfl⟩
    exact sub_eq_zero.mpr (hcoeff i)
  refine B.paired_flag_uniqueness P hspan hp C h₀ ?_ A
  intro i
  have he := hj (B.matrix_mem_commutantSpace (hp i))
  change B₁.conj (Matrix.toLin' (LinearMap.toMatrix' (P i))) -
    B₂.conj (Matrix.toLin' (LinearMap.toMatrix' (P i))) = 0 at he
  rw [Matrix.toLin'_toMatrix', sub_eq_zero] at he
  refine ⟨B₂.conj (P i), ?_, fun v => show B₂ (P i v) = B₂.conj (P i) (B₂ v) by
    change B₂ (P i v) = B₂ (P i (B₂.symm (B₂ v)))
    rw [B₂.symm_apply_apply]⟩
  rw [← he]
  intro v
  change B₁ (P i v) = B₁ (P i (B₁.symm (B₁ v)))
  rw [B₁.symm_apply_apply]

end ZilberPink.Coordinates.Variation.SquareSpan
