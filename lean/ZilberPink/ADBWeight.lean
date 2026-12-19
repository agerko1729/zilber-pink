import ZilberPink.ADBData

/-!
# Matrix entries and the weight filtration on a Hom space
-/

namespace ZilberPink.Coordinates.SplitLimit.GradedEnd

open Set Matrix WeightEstimate HodgeMinors
noncomputable section

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ}
    (E F : GradedEnd w a)

abbrev Idx := F.D.Index × E.D.Index

def degree (s : E.Idx F) : ℤ := F.D.grade s.1 - E.D.grade s.2

def entry (s : E.Idx F) : Mat r →ₗ[ℂ] ℂ where
  toFun A := F.D.B.coord s.1 (A.mulVec (E.D.B s.2))
  map_add' _ _ := by rw [add_mulVec,map_add]
  map_smul' _ _ := by simp [smul_mulVec]

theorem basis_level (i : E.D.Index) : E.D.B i ∈ E.D.level (E.D.grade i) := by
  apply (E.D.mem_level _ _).mpr
  intro s hs
  have he : i ≠ s := fun he => lt_irrefl _ (he ▸ hs)
  simp [Module.Basis.coord_apply,he]

theorem weight_iff (k : ℤ) (A : Mat r) : A ∈ E.weight F k ↔
    ∀ s, k < E.degree F s → E.entry F s A = 0 := by
  classical
  constructor
  · intro h s hs
    exact (F.D.mem_level _ _).mp (h _ (E.basis_level s.2)) s.1 (by unfold degree at hs; omega)
  intro h j v hv
  apply (F.D.mem_level _ _).mpr
  intro s hs
  rw [← E.D.B.sum_repr v,mulVec_sum,map_sum]
  apply Finset.sum_eq_zero
  intro t _
  rw [mulVec_smul,map_smul]
  by_cases ht : j < E.D.grade t
  · rw [← Module.Basis.coord_apply,(E.D.mem_level _ _).mp hv t ht,zero_smul]
  have he := h (s,t) (show k < F.D.grade s-E.D.grade t by omega)
  change F.D.B.coord s (A.mulVec (E.D.B t)) = 0 at he
  rw [he,smul_zero]

theorem entry_ext {A B : Mat r} (he : ∀ s, E.entry F s A = E.entry F s B) : A = B := by
  apply E.D.matrix_ext
  intro t
  apply F.D.coord_ext
  exact fun s => he (s,t)

theorem exists_depth : ∃ d : ℕ, E.weight F (-(d:ℤ)-1) = ⊥ := by
  obtain ⟨k,hk⟩ := (finite_range (E.degree F)).bddBelow
  refine ⟨k.natAbs,bot_unique fun A hA => E.entry_ext F fun s => ?_⟩
  rw [map_zero]
  have he := hk (mem_range_self s)
  exact (E.weight_iff F _ _).mp hA s (by omega)

theorem entry_real (s : E.Idx F) (A : Mat r) :
    star (E.entry F s A) = E.entry F s (A.map (starRingEnd ℂ)) := by
  change star (F.D.B.coord _ (A.mulVec _)) = _
  rw [F.D.real_coord F.rel.n.1,star_map,E.D.real_basis E.rel.n.1]
  rfl

end
end ZilberPink.Coordinates.SplitLimit.GradedEnd
