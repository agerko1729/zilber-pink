import ZilberPink.MTLocalSection
import ZilberPink.MTQuotientGroup
import ZilberPink.OrbitRank

/-!
# Mumford–Tate groups of compatible rational quotients

The linear map induced by a rational Hodge quotient takes
the entire complex group and Lie space onto those of the
target. Invariance under field automorphisms gives rational
equations for the algebraic image closure. A local section and
classical connectedness give surjectivity on complex points.
-/

namespace ZilberPink.Coordinates.MTQuotient

open Filter Set MatrixWords
open scoped Topology Matrix.Norms.Elementwise

variable {r s : ℕ} (P : MTQuotient r s) {G : Set (Mat r)}

/-- The invertible part of the affine image closure is rational. -/
theorem rational_image_closure (hG : RationalGroup G) (hr : ∀ A ∈ G, P.Respects A) :
    RationalGroup {T | T.det ≠ 0 ∧ T ∈ affine (P.l '' G)} := by
  let F := fun _ : Unit => P.l '' G
  have he : products F = P.l '' G := by
    apply Subset.antisymm _ (subset_products F ())
    apply iUnion_subset
    intro l
    induction l with
    | nil => exact singleton_subset_iff.mpr ⟨1, hG.one_mem, P.l_one⟩
    | cons i l ih =>
      rintro _ ⟨_, ⟨A, hA, rfl⟩, Y, hY, rfl⟩
      obtain ⟨B, hB, rfl⟩ := ih hY
      exact ⟨A * B, hG.mul_mem _ hA _ hB, P.l_mul (hr _ hA) _⟩
  have h : RationalGroup (groupClosure F) := by
    apply rational_groupClosure
    rw [he]
    rintro σ _ ⟨A, hA, rfl⟩
    exact ⟨A.map σ, hG.map_mem σ hA, P.l_map σ A⟩
  simpa only [groupClosure, he] using h

namespace Compatible

variable {P} {w : ℤ} {a : Fin r → ℤ} {B : Mat r} {b : Fin s → ℤ} {C : Mat s}
    (h : P.Compatible w a B b C) (hB : B.det ≠ 0) (hC : C.det ≠ 0)
include h hB hC

theorem pointGroup_le_affine_image :
    pointGroup w b C ⊆ affine (P.l '' pointGroup w a B) := by
  have hG := P.rational_image_closure (rational_pointGroup w a B hB) (fun _ hA => h.respects_pointGroup hB hA)
  have ht : hodgeTorus w b C ⊆ {T | T.det ≠ 0 ∧ T ∈ affine (P.l '' pointGroup w a B)} := by
    intro T hT
    refine ⟨torus_invertible w b C hC hT, subset_affine _ ?_⟩
    obtain ⟨z, hz, he⟩ := hT
    exact ⟨torusOperator w a B z, torus_le_pointGroup _ _ _ (torusOperator_mem _ _ _ hB hz),
      (h.l_torusOperator hz).trans ((torusOperator_iff w b C hC z T).mpr he).symm⟩
  exact fun _ hT => (pointGroup_le w b C hG ht hT).2

theorem exists_pointGroup_lift :
    ∃ L : Mat s → Mat r, AnalyticAt ℂ L 1 ∧ L 1 = 1 ∧
      ∀ᶠ T in 𝓝 1, T ∈ pointGroup w b C → L T ∈ pointGroup w a B ∧ P.l (L T) = T :=
  P.exists_local_lift (rational_pointGroup w a B hB) (prime_pointGroup w a hB)
    (rational_pointGroup w b C hC) (fun _ hA => h.respects_pointGroup hB hA)
    (h.maps_pointGroup hB hC) (h.pointGroup_le_affine_image hB hC)

theorem surjOn_pointGroup : SurjOn P.l (pointGroup w a B) (pointGroup w b C) := by
  obtain ⟨_, _, _, he⟩ := h.exists_pointGroup_lift hB hC
  exact P.surjOn_of_local_lift (rational_pointGroup w a B hB) (rational_pointGroup w b C hC)
    (isConnected_pointGroup w b hC).isPreconnected (fun _ hA => h.respects_pointGroup hB hA) he

theorem image_pointGroup : P.l '' pointGroup w a B = pointGroup w b C :=
  Subset.antisymm (image_subset_iff.mpr (h.maps_pointGroup hB hC)) (h.surjOn_pointGroup hB hC)

theorem surjOn_lie : SurjOn P.l (lie (pointGroup w a B)) (lie (pointGroup w b C)) := by
  obtain ⟨_, hL, h₀, he⟩ := h.exists_pointGroup_lift hB hC
  exact P.surjOn_lie_of_local_lift hL h₀ he

theorem image_lie : P.l '' lie (pointGroup w a B) = lie (pointGroup w b C) :=
  Subset.antisymm (image_subset_iff.mpr (h.maps_lie hB hC)) (h.surjOn_lie hB hC)

theorem map_lieSpace :
    (lieSpace (rational_pointGroup w a B hB)).map P.l = lieSpace (rational_pointGroup w b C hC) :=
  SetLike.coe_injective (h.image_lie hB hC)

end Compatible
end ZilberPink.Coordinates.MTQuotient
