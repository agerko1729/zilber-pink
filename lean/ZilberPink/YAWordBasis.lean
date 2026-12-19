import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Integral word combinations in a basis starting with the identity
-/

namespace ZilberPink.Trace
open Module
noncomputable section

variable {A : Type*} [Ring A]

theorem basis_one [Module.Finite ℤ A] [Module.Free ℤ A] (a : A →ₗ[ℤ] ℤ) (ha : a 1 = 1) :
    ∃ (n : ℕ) (B : Basis (Unit ⊕ Fin n) ℤ A), B (.inl ()) = 1 := by
  let f : ℤ × a.ker →ₗ[ℤ] A :=
    (LinearMap.toSpanSingleton ℤ A 1).coprod a.ker.subtype
  have hf (p : ℤ × a.ker) : f p = p.1 • (1 : A) + p.2.val := rfl
  have hs (p : ℤ × a.ker) : a (f p) = p.1 := by
    rw [hf, map_add, map_smul, ha, LinearMap.mem_ker.mp p.2.property]
    simp
  have he : Function.Bijective f := by
    constructor
    · intro x y h
      have h₁ : x.1 = y.1 := by rw [← hs x, ← hs y, h]
      rw [hf, hf, h₁] at h
      exact Prod.ext h₁ (Subtype.ext (add_left_cancel h))
    · intro x
      have hx : x - a x • (1 : A) ∈ a.ker := by
        rw [LinearMap.mem_ker, map_sub, map_smul, ha]
        simp
      refine ⟨(a x,⟨x - a x • (1 : A),hx⟩),?_⟩
      rw [hf]
      exact add_sub_cancel _ _
  obtain ⟨n,b⟩ := Submodule.basisOfPid (Module.finBasis ℤ A) a.ker
  refine ⟨n,((Basis.singleton Unit ℤ).prod b).map (LinearEquiv.ofBijective f he), ?_⟩
  change f (((Basis.singleton Unit ℤ).prod b) (.inl ())) = 1
  simp [hf]

variable {W D : Type*} [Group W] [Fintype D]

theorem basis_words (ρ : W →* A) (B : Basis D ℤ A) (e : D) (he : B e = 1)
    (hspan : Submodule.span ℤ (Set.range ρ) = ⊤) :
    ∃ (T : Finset W) (b : D → T → ℤ),
      (∀ j, ∑ a, b j a • ρ a.val = B j) ∧ (∀ a, b e a ≠ 0 → a.val = 1) := by
  classical
  have hv (j : D) : ∃ z : W →₀ ℤ, z.sum (fun a c => c • ρ a) = B j ∧
      (j = e → z = Finsupp.single 1 1) := by
    by_cases h : j = e
    · refine ⟨Finsupp.single 1 1, ?_, fun _ => rfl⟩
      simp [h,he]
    · obtain ⟨z,hz⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp
        (show B j ∈ Submodule.span ℤ (Set.range ρ) by rw [hspan]; exact Submodule.mem_top)
      exact ⟨z,hz,fun hh => (h hh).elim⟩
  choose c hc he' using hv
  let T := Finset.univ.biUnion (fun j => (c j).support)
  refine ⟨T,fun j a => c j a.val, ?_, ?_⟩
  · intro j
    have hj : (c j).support ⊆ T :=
      Finset.subset_biUnion_of_mem (fun k => (c k).support) (Finset.mem_univ j)
    rw [← hc j, Finsupp.sum_of_support_subset _ hj (fun a (r : ℤ) => r • ρ a)
      (fun _ _ => zero_smul _ _)]
    exact Finset.sum_coe_sort T (fun a => c j a • ρ a)
  · intro a ha
    by_contra h
    apply ha
    change c e a.val = 0
    rw [he' e rfl, Finsupp.single_eq_of_ne h]

end
end ZilberPink.Trace
