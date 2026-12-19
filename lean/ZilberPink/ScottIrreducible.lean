import ZilberPink.ScottMatrices
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Invertibility of a nonzero intertwiner between equal-dimensional representations
-/

namespace ZilberPink.Scott

open Set Function

variable {K G : Type} [Field K] [Group G] {r : ℕ} {ρ τ : G →* Mat K r}

/-- Absence of a proper nonzero invariant subspace over the indicated field. -/
def Irreducible (ρ : G →* Mat K r) : Prop :=
  ∀ U : Submodule K (Fin r → K), (∀ g x, x ∈ U → (ρ g).mulVec x ∈ U) → U = ⊥ ∨ U = ⊤

theorem Irreducible.comp {H : Type} [Group H] (h : Irreducible ρ) (f : H →* G)
    (hf : Surjective f) : Irreducible (ρ.comp f) := by
  intro U hU
  apply h U
  intro g
  obtain ⟨k,rfl⟩ := hf g
  exact hU k

theorem Irreducible.isUnit_of_source (h : Irreducible ρ) {X : Mat K r}
    (hn : X ≠ 0) (he : ∀ g, τ g * X = X * ρ g) : IsUnit X := by
  have hs (g : G) (v : Fin r → K) (hv : v ∈ X.mulVecLin.ker) :
      (ρ g).mulVec v ∈ X.mulVecLin.ker := by
    change X.mulVec v = 0 at hv
    change X.mulVec ((ρ g).mulVec v) = 0
    rw [Matrix.mulVec_mulVec,← he,← Matrix.mulVec_mulVec,hv,Matrix.mulVec_zero]
  rcases h X.mulVecLin.ker hs with h₀ | h₁
  · exact Matrix.mulVec_injective_iff_isUnit.mp (LinearMap.ker_eq_bot.mp h₀)
  apply False.elim
  apply hn
  refine Matrix.ext_iff_mulVec.mpr fun v => ?_
  rw [Matrix.zero_mulVec]
  exact show v ∈ X.mulVecLin.ker from h₁.symm ▸ Submodule.mem_top

theorem Irreducible.isUnit_of_target (h : Irreducible τ) {X : Mat K r}
    (hn : X ≠ 0) (he : ∀ g, τ g * X = X * ρ g) : IsUnit X := by
  have hs (g : G) (v : Fin r → K) (hv : v ∈ X.mulVecLin.range) :
      (τ g).mulVec v ∈ X.mulVecLin.range := by
    obtain ⟨w,rfl⟩ := hv
    refine ⟨(ρ g).mulVec w,?_⟩
    change X.mulVec ((ρ g).mulVec w) = (τ g).mulVec (X.mulVec w)
    rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,he]
  rcases h X.mulVecLin.range hs with h₀ | h₁
  · apply False.elim
    apply hn
    refine Matrix.ext_iff_mulVec.mpr fun v => ?_
    rw [Matrix.zero_mulVec]
    exact show X.mulVec v ∈ (⊥ : Submodule K (Fin r → K)) from h₀ ▸ LinearMap.mem_range_self _ v
  exact Matrix.mulVec_surjective_iff_isUnit.mp (LinearMap.range_eq_top.mp h₁)

theorem trace_eq_of_similar {A B Q : Mat K r} (hu : IsUnit Q) (he : A * Q = Q * B) :
    A.trace = B.trace := by
  obtain ⟨U,rfl⟩ := hu
  have h := congrArg (fun X => X * (↑U⁻¹ : Mat K r)) he
  dsimp only at h
  rw [mul_assoc,Units.mul_inv,mul_one] at h
  rw [h,Matrix.trace_units_conj]

end ZilberPink.Scott
