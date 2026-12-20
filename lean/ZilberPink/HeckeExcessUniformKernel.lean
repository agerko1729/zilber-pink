import ZilberPink.HeckeExcessSeed
import Mathlib.LinearAlgebra.Matrix.Dual

/-!
# A polynomial system of linear equations has a closed rank deficiency locus
-/

namespace ZilberPink.Legendre.HeckeExcess

open Set MvPolynomial
noncomputable section
variable {k : ℕ} {J : Type} [Fintype J]

private def row (u : Seed k) : (J → MvPolynomial (Index k) ℂ) →ₗ[ℂ] (J → ℂ) :=
  LinearMap.pi fun i => (aeval u).toLinearMap.comp (LinearMap.proj i)

theorem closed_kernel (p : ℕ → J → MvPolynomial (Index k) ℂ) :
    IsClosed {b : (Seed.base k).X | ∃ c : J → ℂ, c ≠ 0 ∧ ∀ n, ∑ i, c i * eval (Seed.read b) (p n i) = 0} := by
  classical
  let H := Submodule.span ℂ (range p)
  let D := dotProductEquiv ℂ J
  apply isClosed_of_closure_subset
  intro b hb
  let u := Seed.read b
  have he : H.map (row u) ≠ ⊤ := by
    intro he
    have hr (i : J) : (1 : Matrix J J ℂ) i ∈ H.map (row u) := by rw [he]; exact Submodule.mem_top
    choose A hA h₀ using fun i => Submodule.mem_map.mp (hr i)
    let M : Matrix J J (MvPolynomial (Index k) ℂ) := A
    have h₁ : M.map (eval u) = 1 := funext h₀
    have h₂ : eval u M.det = 0 := by
      apply closure_minimal _ (Seed.closed M.det) hb
      rintro t ⟨c,hc,ht⟩
      let v := Seed.read t
      change eval v M.det = 0
      rw [RingHom.map_det]
      apply Matrix.exists_mulVec_eq_zero_iff.mp
      have h : H ≤ ((D c).comp (row v)).ker := Submodule.span_le.mpr (by
        rintro _ ⟨n,rfl⟩
        exact ht n)
      refine ⟨c,hc,funext fun i => ?_⟩
      change dotProduct (row v (A i)) c = 0
      rw [dotProduct_comm]
      exact h (hA i)
    rw [RingHom.map_det] at h₂
    change (M.map (eval u)).det = 0 at h₂
    rw [h₁,Matrix.det_one] at h₂
    exact one_ne_zero h₂
  obtain ⟨f,hf,hg⟩ := (H.map (row u)).exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr he)
  obtain ⟨c,rfl⟩ := D.surjective f
  refine ⟨c,fun h => hf (by rw [h,map_zero]),fun n => ?_⟩
  exact hg (Submodule.mem_map.mpr ⟨p n,Submodule.subset_span ⟨n,rfl⟩,rfl⟩)

end
end ZilberPink.Legendre.HeckeExcess
