import ZilberPink.ABWIndex
import ZilberPink.ABQShift

/-!
# Saturated index and passage to a separating quotient

Pullback identifies the full dual of the quotient with
the saturated row span in the presentation. Clearing a
finite annihilator on the presentation clears the
enlargement of the quotient with the same shift.
-/

namespace ZilberPink.DyadicOrbit

open Module
noncomputable section

local notation "R" => ℤ_[2]

namespace Action

variable {Γ E F : Type} [Group Γ] [AddCommGroup E] [Module R E] [AddCommGroup F] [Module R F]
    (A : Action Γ E) (B : Action Γ F) (L : E →ₗ[R] F)

structure Presentation : Prop where
  surjective : Function.Surjective L
  rows : ∀ g x, B.row g (L x) = A.row g x
  separates : B.Separates

variable {A B L}

theorem Presentation.ker_eq (h : A.Presentation B L) : L.ker = A.annihilator := by
  ext v
  rw [LinearMap.mem_ker,A.mem_annihilator]
  constructor
  · intro hv g
    rw [← h.rows,hv,map_zero]
  intro hv
  exact h.separates _ fun g => (h.rows g v).trans (hv g)

theorem Presentation.map_rows (h : A.Presentation B L) : B.rows.map L.dualMap = A.rows := by
  rw [Action.rows,Submodule.map_span,← Set.range_comp]
  rw [show L.dualMap ∘ B.row = A.row from funext fun g => LinearMap.ext (h.rows g)]
  rfl

theorem Presentation.killed (h : A.Presentation B L) {m j : ℕ} {D : Submodule R E}
    (hc : A.Captures m j D) (hd : D ≤ A.annihilator) : B.Killed m j := by
  intro v hv
  obtain ⟨x,rfl⟩ := h.surjective v
  obtain ⟨a,ha,b,hb,he⟩ := Submodule.mem_sup.mp (hc x (A.mem_bandKernel.mpr fun g => by rw [← h.rows]; exact hv g))
  have hz : L a = 0 := (show D ≤ L.ker by rwa [h.ker_eq]) ha
  rw [← map_smul,← he,map_add,hz,zero_add]
  exact map_multiples _ hb

theorem Presentation.index_eq [Module.Finite R E] [Module.Finite R F] [Module.Free R F]
    (h : A.Presentation B L) : B.index = A.saturatedIndex := by
  have hl : L.dualMap.range = saturation A.rows := by
    rw [L.range_dualMap_eq_dualAnnihilator_ker_of_surjective h.surjective,h.ker_eq,A.saturation_rows]
  have hi : Function.Injective L.dualMap := LinearMap.dualMap_injective_of_surjective h.surjective
  have hc : A.rows.comap L.dualMap = B.rows := by
    rw [← h.map_rows,Submodule.comap_map_eq_of_injective hi]
  have he := A.rows.toAddSubgroup.index_comap L.dualMap.toAddMonoidHom
  change (A.rows.comap L.dualMap).toAddSubgroup.index = A.rows.toAddSubgroup.relIndex L.dualMap.range.toAddSubgroup at he
  rw [hc,hl] at he
  obtain ⟨_,h₁,h₂,_⟩ := B.exists_index h.separates
  exact (h₂.trans h₁.symm).trans he

end Action

end
end ZilberPink.DyadicOrbit
