import ZilberPink.SpinInnerFlow

/-!
# Pinning matrix deformations by traces of pairs and triples
-/

namespace ZilberPink.Fuchsian.SpinSquare

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates
variable {r : ℕ} {I : Type*}

namespace Inner

theorem column (X : Mat r) (i o : Fin r) :
    X * Matrix.single i o 1 = ∑ j, X j i • Matrix.single j o (1:ℂ) := by
  ext a b
  by_cases h : b = o
  · subst b
    simp [Matrix.mul_single_apply_same,Matrix.sum_apply,Matrix.single_apply]
  rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ h]
  simp [Matrix.sum_apply,Ne.symm h]

theorem exists_commutator (D : Mat r →ₗ[ℂ] Mat r) (h : ∀ X Y, D (X*Y) = D X*Y+X*D Y) :
    ∃ E : Mat r, ∀ X, D X = E*X-X*E := by
  cases r with
  | zero => exact ⟨0,fun _ => Matrix.ext fun i => Fin.elim0 i⟩
  | succ r =>
    let E : Mat (r+1) := fun i j => D (Matrix.single j 0 1) i 0
    refine ⟨E,fun X => eq_sub_iff_add_eq.mpr (Matrix.ext fun i j => ?_)⟩
    have h₁ := congrArg (fun A : Mat (r+1) => A i 0) (h X (Matrix.single j 0 1))
    rw [column,map_sum] at h₁
    simp only [map_smul,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Matrix.add_apply,
      Matrix.mul_single_apply_same,mul_one] at h₁
    change D X i j + (X * D (Matrix.single j 0 1)) i 0 = ∑ k, D (Matrix.single k 0 1) i 0 * X k j
    rw [←h₁]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

end Inner

/-- When the original matrices span the full matrix algebra, stationary
pair and triple traces force one simultaneous infinitesimal change of basis.
It also applies to any further matrix satisfying only the pair conditions. -/
theorem exists_inner (b d : I → Mat r) (hb : Submodule.span ℂ (range b) = ⊤)
    (h₂ : ∀ i j, Matrix.trace (d i*b j+b i*d j) = 0)
    (h₃ : ∀ i j k, Matrix.trace (d i*b j*b k+b i*d j*b k+b i*b j*d k) = 0) :
    ∃ E : Mat r, ∀ R L : Mat r, (∀ i, Matrix.trace (d i*R+b i*L) = 0) → L = E*R-R*E := by
  obtain ⟨D,hD⟩ := Inner.exists_flow hb h₂
  obtain ⟨E,hE⟩ := Inner.exists_commutator D (Inner.leibniz hb h₂ D hD h₃)
  exact ⟨E,fun X Y h => ((hD X).unique hb h).symm.trans (hE X)⟩

end
end ZilberPink.Fuchsian.SpinSquare
