import ZilberPink.ConeOperations
import ZilberPink.ConeSeparation
import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Recovering a cone from a hypersurface and its residual projection

Suppose a homogeneous equation cuts out a subset of a cone. If
the projection of what remains satisfies a nonzero homogeneous
equation, we can cover the remainder by an analytic subcone
missing an affine line. The separation theorem applies to this
subcone.
-/

namespace ZilberPink.Coordinates.AnalyticCone

open MvPolynomial Set

variable {d : ℕ} {S : Set (Vec (d + 1))}

private theorem exists_nonzero_eval (hd : 0 < d) {q : MvPolynomial (Fin d) ℂ} (hq : q ≠ 0) :
    ∃ y : Vec d, y ≠ 0 ∧ eval y q ≠ 0 := by
  let i : Fin d := ⟨0, hd⟩
  by_contra! h
  apply mul_ne_zero hq (X_ne_zero i)
  apply MvPolynomial.funext
  intro y
  by_cases hy : y = 0
  · simp [hy]
  · simp [h y hy]

/-- The residual cone may include part of the hypersurface. Keeping
its vertex also handles an empty residual projection. -/
theorem algebraic_of_residual (hS : AnalyticCone S) (hd : 0 < d)
    (hproj : ∀ (T : Set (Vec (d + 1))), AnalyticCone T →
      ∀ e : (Vec d × ℂ) ≃L[ℂ] Vec (d + 1), e (0, 1) ∉ T → AlgebraicCone (Cone.projection e T))
    (hfull : ∀ (T : Set (Vec (d + 1))), AnalyticCone T →
      ∀ e : (Vec d × ℂ) ≃L[ℂ] Vec (d + 1), e (0, 1) ∉ T →
        Cone.projection e T = univ → Cone.ContainsHypersurface T)
    (e : (Vec d × ℂ) ≃L[ℂ] Vec (d + 1)) (he : e (0, 1) ∉ S)
    {p : MvPolynomial (Fin (d + 1)) ℂ} {q : MvPolynomial (Fin d) ℂ} {m n : ℕ}
    (hp : ∀ x (a : ℂ), a ≠ 0 → eval (a • x) p = a ^ m * eval x p)
    (hs : {x | eval x p = 0} ⊆ S) (hq : q ≠ 0)
    (hq' : ∀ y (a : ℂ), a ≠ 0 → eval (a • y) q = a ^ n * eval y q)
    (hr : ∀ y ∈ Cone.projection e {x ∈ S | eval x p ≠ 0}, eval y q = 0) :
    AlgebraicCone S := by
  let L := (LinearMap.fst ℂ (Vec d) ℂ).comp e.symm.toLinearEquiv.toLinearMap
  have hL (y z) : L (e (y, z)) = y := congrArg Prod.fst (e.symm_apply_apply (y, z))
  obtain ⟨r, hr'⟩ := Cone.linear_pullback L q
  have hscale (x : Vec (d + 1)) (a : ℂ) (ha : a ≠ 0) :
      eval (a • x) r = a ^ n * eval x r := by rw [hr', map_smul, hq' _ _ ha, hr']
  let T := S ∩ ({0} ∪ {x | eval x r = 0})
  have hT : AnalyticCone T := hS.inter
    ((AlgebraicCone.origin.union (AlgebraicCone.hypersurface hscale)).analyticCone (Or.inl rfl))
  obtain ⟨y, hy, hny⟩ := exists_nonzero_eval hd hq
  have hv : e (0, 1) ∉ T := fun h => he h.1
  have ht (z : ℂ) : e (y, 0) + z • e (0, 1) ∉ T := by
    have h : L (e (y, 0) + z • e (0, 1)) = y := by rw [map_add, map_smul, hL, hL, smul_zero, add_zero]
    rintro ⟨_, h₀ | h₀⟩
    · rw [mem_singleton_iff.mp h₀, map_zero] at h
      exact hy h.symm
    · apply hny
      rwa [← h, ← hr']
  have hTa := hT.algebraic_of_projections (hproj _ hT) (hfull _ hT) hv ht
  have hST : S = {x | eval x p = 0} ∪ T := by
    refine Subset.antisymm (fun x hx => ?_) (union_subset hs inter_subset_left)
    by_cases hn : eval x p = 0
    · exact Or.inl hn
    have hx' : L x ∈ Cone.projection e {x ∈ S | eval x p ≠ 0} :=
      (Cone.mem_projection_iff e x).mpr ⟨0, by simpa using And.intro hx hn⟩
    exact Or.inr ⟨hx, Or.inr ((hr' x).trans (hr _ hx'))⟩
  rw [hST]
  exact (AlgebraicCone.hypersurface hp).union hTa

end ZilberPink.Coordinates.AnalyticCone
