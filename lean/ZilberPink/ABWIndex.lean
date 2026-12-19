import ZilberPink.ABWReduced

/-!
# The index inside the saturation of the orbit rows

The dual of the reduced quotient is the saturated row
lattice. Hence killing the common kernel on one band
gives an index bound even for a nonseparating action.
-/

namespace ZilberPink.DyadicOrbit

open Module
noncomputable section

local notation "R" => ℤ_[2]
variable {E Γ : Type} [AddCommGroup E] [Module R E] [Group Γ]

namespace Action

variable (A : Action Γ E)

def saturatedIndex : ℕ := A.rows.toAddSubgroup.relIndex (saturation A.rows).toAddSubgroup

theorem reduced_rows : A.reduced.rows.map A.annihilator.mkQ.dualMap = A.rows := by
  rw [rows,Submodule.map_span,← Set.range_comp]
  rfl

private theorem dual_le_range : A.annihilator.dualAnnihilator ≤ A.annihilator.mkQ.dualMap.range := by
  intro f hf
  have he : A.annihilator ≤ f.ker := (Submodule.mem_dualAnnihilator f).mp hf
  exact ⟨A.annihilator.liftQ f he,rfl⟩

private theorem saturated_le_dual : saturation A.rows ≤ A.annihilator.dualAnnihilator := by
  rintro f ⟨c,hc,hf⟩
  rw [← A.reduced_rows] at hf
  obtain ⟨t,_,he⟩ := hf
  apply (Submodule.mem_dualAnnihilator f).mpr
  intro x hx
  have hz : A.annihilator.mkQ x = 0 := (Submodule.Quotient.mk_eq_zero _).mpr hx
  have hh : c * f x = t (A.annihilator.mkQ x) := DFunLike.congr_fun he.symm x
  rw [hz,map_zero] at hh
  exact (mul_eq_zero.mp hh).resolve_left hc

variable [Module.Finite R E]

private theorem range_le_saturated : A.annihilator.mkQ.dualMap.range ≤ saturation A.rows := by
  rintro _ ⟨v,rfl⟩
  obtain ⟨t,_,_,ht,_⟩ := A.reduced.exists_index A.reduced_separates
  refine ⟨(2:R)^t,pow_ne_zero _ two_ne_zero,?_⟩
  rw [← A.reduced_rows]
  exact ⟨(2:R)^t • v,ht ⟨v,rfl⟩,map_smul _ _ _⟩

theorem saturation_rows : saturation A.rows = A.annihilator.dualAnnihilator :=
  le_antisymm A.saturated_le_dual (A.dual_le_range.trans A.range_le_saturated)

theorem saturatedIndex_eq : A.saturatedIndex = A.reduced.embedding.range.toAddSubgroup.index := by
  let L := A.annihilator.mkQ.dualMap
  have hl : L.range = saturation A.rows :=
    le_antisymm A.range_le_saturated (A.saturated_le_dual.trans A.dual_le_range)
  have hi : Function.Injective L := LinearMap.dualMap_injective_of_surjective A.annihilator.mkQ_surjective
  have hm : A.rows.comap L = A.reduced.rows := by
    rw [← A.reduced_rows,Submodule.comap_map_eq_of_injective hi]
  have he := A.rows.toAddSubgroup.index_comap L.toAddMonoidHom
  change (A.rows.comap L).toAddSubgroup.index = A.rows.toAddSubgroup.relIndex L.range.toAddSubgroup at he
  rw [hm,hl] at he
  obtain ⟨_,h₁,h₂,_⟩ := A.reduced.exists_index A.reduced_separates
  exact he.symm.trans (h₁.trans h₂.symm)

theorem saturatedIndex_bound {m j : ℕ} (hj : j < m) {D : Submodule R E}
    (hc : A.Captures m j D) (hd : D ≤ A.annihilator) :
    0 < A.saturatedIndex ∧ A.saturatedIndex ≤ 2^(j * finrank R E) := by
  rw [A.saturatedIndex_eq]
  obtain ⟨_,_,he,_⟩ := A.reduced.exists_index A.reduced_separates
  refine ⟨he.symm ▸ pow_pos (by decide) _,?_⟩
  exact (A.reduced.index_le_of_killed A.reduced_separates hj (A.reduced_killed hc hd)).trans
    (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ A.annihilator.finrank_quotient_le))

end Action

end
end ZilberPink.DyadicOrbit
