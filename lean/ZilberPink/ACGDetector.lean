import ZilberPink.ACGHull

/-!
# A determinant line for the bounded-degree hull

There is no algebraicity hypothesis on the subgroup.
Only the span in the tested degree must be rational.
-/

namespace ZilberPink.Coordinates.Tensor

open Set DyadicOrbit.MatrixRows
noncomputable section

variable {Γ : Type} [Group Γ] {r d H : ℕ} (T : Γ →* Mat r)

theorem det_monoidHom (g : Γ) : (T g).det ≠ 0 := by
  have h : (T g).det * (T g⁻¹).det = 1 := by rw [← Matrix.det_mul,← map_mul,mul_inv_cancel,map_one,Matrix.det_one]
  exact fun he => by simp [he] at h

theorem exists_hull_detector (h : BoundedRows (range T) d H) :
    ∃ (G : Set (Mat r)) (D : LineDetector G),
      D.m = d ∧ D.k ≤ Fintype.card (Slot r d × Slot r d) ∧
      range T ⊆ G ∧ ∀ A ∈ G, act d A ∈ hull d (range T) := by
  obtain ⟨k,B,hi,hb,hu⟩ := hull_columns_of_map d (map_hull_of_rows h)
  let G := {A : Mat r | A.det ≠ 0 ∧ ∀ X ∈ hull d (range T),act d A * X ∈ hull d (range T)}
  have hk : k ≤ Fintype.card (Slot r d × Slot r d) := by
    simpa only [Fintype.card_fin,Module.finrank_pi] using hb.fintype_card_le_finrank
  refine ⟨G,⟨d,k,Plucker.minors B,Plucker.minors_lift (Int.castRingHom ℂ) hi,
    Plucker.minors_ne_zero hb,?_⟩,rfl,hk,?_,?_⟩
  · intro A
    exact and_congr_right fun ht => (line_iff_preserves_hull hb hu A ht).symm
  · rintro _ ⟨g,rfl⟩
    refine ⟨det_monoidHom T g,?_⟩
    have he : hull d (range T) ≤ (hull d (range T)).comap (left (act d (T g))) := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨_,⟨i,rfl⟩,rfl⟩
      change act d (T g) * act d (T i) ∈ hull d (range T)
      rw [← act_mul,← map_mul]
      exact act_mem d _ (mem_range_self _)
    exact fun _ hx => he hx
  intro A hA
  have ht := hA.2 _ (act_mem d (range T) (mem_range_self (1:Γ)))
  rwa [map_one,act_one,mul_one] at ht

end
end ZilberPink.Coordinates.Tensor
