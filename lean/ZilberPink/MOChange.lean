import ZilberPink.MONormalizer
import ZilberPink.ReferenceLattice

/-!
# Algebraic monodromy in changing reference fibers

Conjugate each loop by a path. Rationality propagates the
conjugation rule to the Zariski closure in GL.
-/

namespace ZilberPink.Coordinates

open Set

variable {r : ℕ}

theorem RationalChange.act_inv_matrix (e : RationalChange r) {A : Mat r} (ha : A.det ≠ 0) :
    (e.act A)⁻¹ = e.act A⁻¹ := by
  apply Matrix.inv_eq_right_inv
  rw [← e.act_mul, A.mul_nonsing_inv (isUnit_iff_ne_zero.mpr ha), e.act_one]

theorem RationalChange.maps_groupNormalizer (e : RationalChange r) {G H : Set (Mat r)}
    (h : MapsTo e.act G H) (k : MapsTo e.reverse.act H G) :
    MapsTo e.act (groupNormalizer G) (groupNormalizer H) := by
  rintro A ⟨ha, hx⟩
  refine ⟨(e.det_act _).trans_ne ha, fun X hX => ?_⟩
  have hm := h (hx _ (k hX))
  rwa [e.act_mul, e.act_mul, e.act_reverse, ← e.act_inv_matrix ha] at hm

namespace Variation

variable {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n} (V : Variation M r)
    {x z : X}

theorem transport_maps_algebraicMonodromy (γ : Path (M.point x) (M.point z)) :
    MapsTo (V.transportChange γ).act (V.algebraicMonodromy x) (V.algebraicMonodromy z) := by
  let e := V.transportChange γ
  change matrixClosure (V.monodromyGroup x) ⊆ e.act ⁻¹' V.algebraicMonodromy z
  apply matrixClosure_le _ (e.rational_preimage (V.rational_algebraicMonodromy z))
  rintro _ ⟨η, rfl⟩
  have he : e * V.transportChange η * e⁻¹ ∈ V.monodromyGroup z := by
    refine ⟨γ.symm.trans (η.trans γ), ?_⟩
    rw [V.transportChange_trans_mul, V.transportChange_trans_mul, V.transportChange_symm]
  exact mem_matrixClosure _ he

theorem generic_normalizes_of_point
    (h : ∀ x, V.markedGroup x x ⊆ groupNormalizer (V.algebraicMonodromy x)) :
    V.genericGroup z ⊆ groupNormalizer (V.algebraicMonodromy z) := by
  rintro T ⟨x, γ, A, ha, rfl⟩
  have he := V.transport_maps_algebraicMonodromy γ.symm
  rw [V.transportChange_symm] at he
  exact (V.transportChange γ).maps_groupNormalizer (V.transport_maps_algebraicMonodromy γ) he (h _ ha)

end Variation
end ZilberPink.Coordinates
