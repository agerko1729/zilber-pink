import ZilberPink.ChosenQuotient

/-! A rational change of basis acts on subgroups by conjugation. -/

namespace ZilberPink.Coordinates.RationalChange

variable {r : ℕ} (e : RationalChange r) (Γ : Subgroup (RationalChange r))

noncomputable def conjugateGroup : Subgroup (RationalChange r) :=
  Γ.map (MulAut.conj e).toMonoidHom

theorem mem_conjugateGroup (t : RationalChange r) :
    t ∈ e.conjugateGroup Γ ↔ e⁻¹ * t * e ∈ Γ := by
  constructor
  · rintro ⟨g, hg, rfl⟩
    change e⁻¹ * (e * g * e⁻¹) * e ∈ Γ
    simpa [mul_assoc] using hg
  · intro ht
    refine ⟨e⁻¹ * t * e, ht, ?_⟩
    change e * (e⁻¹ * t * e) * e⁻¹ = t
    simp [mul_assoc]

@[simp] theorem conj_mem_conjugateGroup (t : RationalChange r) :
    e * t * e⁻¹ ∈ e.conjugateGroup Γ ↔ t ∈ Γ := by
  rw [mem_conjugateGroup]
  simp [mul_assoc]

@[simp] theorem inv_conjugateGroup :
    e⁻¹.conjugateGroup (e.conjugateGroup Γ) = Γ := by
  ext t
  rw [mem_conjugateGroup, inv_inv, conj_mem_conjugateGroup]

theorem conjugateGroup_mono {Γ H : Subgroup (RationalChange r)} (h : Γ ≤ H) :
    e.conjugateGroup Γ ≤ e.conjugateGroup H :=
  Subgroup.map_mono h

end ZilberPink.Coordinates.RationalChange
