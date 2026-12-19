import ZilberPink.EAParabolic
import ZilberPink.AREndHodge
import ZilberPink.OrbitRank

/-!
# The endomorphism construction preserves orbit dimension

A surjective map on Lie algebras reflecting the parabolic has
the same rank modulo the parabolic on both sides.
-/

namespace ZilberPink

open scoped Matrix.Norms.Elementwise

theorem Filtered.rank_map_of_iff {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] [AddCommGroup W] [Module ℂ W]
    (f : V →ₗ[ℂ] W) (F : Submodule ℂ V) (D : Submodule ℂ W) (U : Submodule ℂ V)
    (h : ∀ X ∈ U, f X ∈ D ↔ X ∈ F) : Filtered.rank D (U.map f) = Filtered.rank F U := by
  have hs : Filtered.Strict f F D U := by
    apply le_antisymm
    · rintro _ ⟨x, ⟨hu, hf⟩, rfl⟩
      exact ⟨⟨x, hu, rfl⟩, (h x hu).mpr hf⟩
    · rintro _ ⟨⟨x, hu, rfl⟩, hd⟩
      exact ⟨x, ⟨hu, (h x hu).mp hd⟩, rfl⟩
  have hk : U ⊓ f.ker ≤ F := fun x hx =>
    (h x hx.1).mp (by rw [LinearMap.mem_ker.mp hx.2]; exact D.zero_mem)
  exact (sub_eq_zero.mp (hs.rank_sub_image.trans (Filtered.rank_eq_zero_of_le hk))).symm

namespace Coordinates.EndHodge

theorem orbit_rank {r : ℕ} (w : ℤ) (a : Fin r → ℤ) {B : Mat r} (hB : B.det ≠ 0) :
    Filtered.rank (parabolicSpace (label a) (action B))
        (lieSpace (rational_pointGroup 0 (label a) (action B) (action_det_ne hB))) =
      Filtered.rank (parabolicSpace a B) (lieSpace (rational_pointGroup w a B hB)) := by
  rw [← map_lieSpace w a hB]
  apply Filtered.rank_map_of_iff
  intro X _
  change fderiv ℂ action 1 X ∈ parabolic (label a) (action B) ↔ X ∈ parabolic a B
  rw [fderiv_action_apply, ad_mem_parabolic_iff hB]

end Coordinates.EndHodge
end ZilberPink
