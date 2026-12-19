import ZilberPink.RiemannFieldModel

/-!
# Pointed stability from equations over a field
-/

namespace ZilberPink.RiemannCover

open Function Set Filter
open scoped Topology
noncomputable section

open PathCover Energy
variable {P : Finset ℂ} {z : punctured P} {E : IntermediateField ℚ Kbar}

theorem InField.fixed {a : ℂ} (ha : InField E a) {σ : ℂ ≃+* ℂ} (hs : σ ∈ fixingLifts z E) : σ a = a := by
  obtain ⟨t,ht,rfl⟩ := ha
  obtain ⟨_,g,hg,h⟩ := hs
  rw [h,(E.mem_fixingSubgroup_iff g).mp hg t ht]

theorem Model.Defined.pointed {n : ℕ} {M : Model P n} {u : M.layer z} (h : Model.Defined E u)
    (σ : baseAut z) (hs : σ.val ∈ fixingLifts z E) : Model.PointedFixed u σ := by
  obtain ⟨hu,F,hF,he⟩ := h
  have hp (p) (hv : p ∈ F) : MvPolynomial.map σ.val.toRingHom p = p := by
    ext i
    rw [MvPolynomial.coeff_map]
    exact (hF p hv i).fixed hs
  have hi (v) : σ.val ∘ v ∈ range M.F.pos ↔ v ∈ range M.F.pos := by
    rw [he,he]
    refine and_congr (σ.property.2 _).not.symm (forall₂_congr fun p hf => ?_)
    have hh := MvPolynomial.map_eval σ.val.toRingHom v p
    rw [hp p hf] at hh
    change MvPolynomial.eval (σ.val.toRingHom ∘ v) p = 0 ↔ _
    rw [← hh,map_eq_zero]
  have k : M.Conjugate σ.val M := by
    apply Subset.antisymm
    · rintro _ ⟨v,hv,rfl⟩; exact (hi v).mpr hv
    intro v hv
    have hh : σ.val ∘ (σ.val.symm ∘ v) = v := funext fun _ => σ.val.apply_symm_apply _
    exact ⟨_,(hi _).mp (hh.symm ▸ hv),hh⟩
  refine ⟨k,M.F.pos_inj ?_⟩
  rw [k.pos]
  exact funext fun i => (hu i).fixed hs

end
end ZilberPink.RiemannCover
