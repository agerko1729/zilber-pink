import Mathlib.RepresentationTheory.Irreducible
import Mathlib.LinearAlgebra.Determinant

/-!
# Comparing extensions of an irreducible representation

Conjugate the second extension back to the coordinates of
the first. Their ratio centralizes the restricted action,
so it is scalar. When the determinants agree, the scalar
is a root of unity.
-/

namespace ZilberPink.Arithmetic

variable {K G V : Type*} [Field K] [Group G] [AddCommGroup V] [Module K V]
    (ρ σ : Representation K G V) (B : V ≃ₗ[K] V) (g : G)

/-- The ratio in the coordinates of the untwisted system. -/
def twistRatio : Module.End K V :=
  B.symm.toLinearMap * σ g * B.toLinearMap * ρ g⁻¹

theorem twistRatio_eq_one_iff :
    twistRatio ρ σ B g = 1 ↔ ∀ v, B (ρ g v) = σ g (B v) := by
  constructor
  · intro h v
    have he := LinearMap.congr_fun h (ρ g v)
    change B.symm (σ g (B (ρ g⁻¹ (ρ g v)))) = ρ g v at he
    rw [← Module.End.mul_apply (ρ g⁻¹), ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply] at he
    exact (B.symm_apply_eq.mp he).symm
  · intro h
    refine LinearMap.ext fun v => ?_
    change B.symm (σ g (B (ρ g⁻¹ v))) = v
    rw [← h, LinearEquiv.symm_apply_apply, ← Module.End.mul_apply, ← map_mul,
      mul_inv_cancel, map_one, Module.End.one_apply]

theorem twistRatio_det (h : (σ g).det = (ρ g).det) :
    (twistRatio ρ σ B g).det = 1 := by
  have he : (B.symm.toLinearMap * σ g * B.toLinearMap).det = (σ g).det :=
    LinearMap.det_conj (σ g) B.symm
  rw [twistRatio, map_mul, he, h, ← map_mul, ← map_mul, mul_inv_cancel, map_one, map_one]

variable (N : Subgroup G) [hN : N.Normal]

theorem twistRatio_commute (h : ∀ u ∈ N, ∀ v, B (ρ u v) = σ u (B v))
    {u : G} (hu : u ∈ N) : Commute (twistRatio ρ σ B g) (ρ u) := by
  let w := g⁻¹ * u * g
  have hw : w ∈ N := hN.conj_mem' u hu g
  have hl : ρ g⁻¹ * ρ u = ρ w * ρ g⁻¹ := by
    rw [← map_mul, ← map_mul, show w * g⁻¹ = g⁻¹ * u from mul_inv_cancel_right _ _]
  have hr : σ g * σ w = σ u * σ g := by
    rw [← map_mul, ← map_mul, show g * w = u * g by simp [w, mul_assoc]]
  have hm : B.toLinearMap * ρ w = σ w * B.toLinearMap := LinearMap.ext (h w hw)
  have hb : B.symm.toLinearMap * σ u = ρ u * B.symm.toLinearMap := by
    refine LinearMap.ext fun v => B.injective ?_
    change B (B.symm (σ u v)) = B (ρ u (B.symm v))
    rw [h u hu, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  change twistRatio ρ σ B g * ρ u = ρ u * twistRatio ρ σ B g
  simp only [twistRatio, mul_assoc]
  rw [hl, ← mul_assoc B.toLinearMap, hm, mul_assoc, ← mul_assoc (σ g), hr, mul_assoc,
    ← mul_assoc B.symm.toLinearMap, hb, mul_assoc]

variable [IsAlgClosed K] [FiniteDimensional K V] [Representation.IsIrreducible (ρ.comp N.subtype)]

theorem twistRatio_scalar (h : ∀ u ∈ N, ∀ v, B (ρ u v) = σ u (B v))
    (hd : (σ g).det = (ρ g).det) :
    ∃ c : K, c ^ Module.finrank K V = 1 ∧ twistRatio ρ σ B g = c • 1 := by
  let R := ρ.comp N.subtype
  let f : Representation.IntertwiningMap R R :=
    ⟨twistRatio ρ σ B g, fun u => (twistRatio_commute ρ σ B g N h u.property).eq⟩
  obtain ⟨c, hc⟩ := Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed.2 f
  have he : twistRatio ρ σ B g = c • 1 := congrArg Representation.IntertwiningMap.toLinearMap hc.symm
  have ht := twistRatio_det ρ σ B g hd
  rw [he, LinearMap.det_smul, map_one, mul_one] at ht
  exact ⟨c, ht, he⟩

end ZilberPink.Arithmetic
