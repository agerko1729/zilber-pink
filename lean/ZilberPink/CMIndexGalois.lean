import ZilberPink.CMIndexPrincipal
import ZilberPink.CMParameterIndex

/-!
# The primitive discriminant is an invariant of the conjugacy class of j
-/

namespace ZilberPink.Legendre

open CM Delta
noncomputable section

theorem Delta.conjugate_primitive_iff {z w : ℂ} {m n : ℕ}
    (hz : z ∈ primitivePoints m) (hw : w ∈ primitivePoints n) :
    (∃ σ : ℂ ≃+* ℂ, σ (J z) = J w) ↔ m=n := by
  constructor
  · rintro ⟨σ,he⟩
    obtain ⟨φ,hφ⟩ := conjugate_principal hz
    obtain ⟨ψ,hψ⟩ := conjugate_principal hw
    have hm := primitivePoints_subset _ (principal_mem_primitivePoints (primitivePoints_subset _ hz))
    have hn := primitivePoints_subset _ (principal_mem_primitivePoints (primitivePoints_subset _ hw))
    apply principal_conjugate_eq hm hn (σ := φ.symm.trans (σ.trans ψ))
    change ψ (σ (φ.symm (J (principal m)))) = J (principal n)
    rw [← hφ,φ.symm_apply_apply,he,hψ]
  rintro rfl
  exact conjugate_of_primitive hz hw

theorem discIndex_eq_iff_conjugate_jInvariant {x y : ℂ} (hx : x ∈ exceptional) (hy : y ∈ exceptional) :
    discIndex x = discIndex y ↔ ∃ σ : ℂ ≃+* ℂ, σ (jInvariant x) = jInvariant y := by
  rw [← conjugate_primitive_iff (mem_discIndex hx).2 (mem_discIndex hy).2,
    ← J_patch _ (Patch.covers hx.1 hx.2.1),← J_patch _ (Patch.covers hy.1 hy.2.1)]
  simp only [map_add,map_ofNat,add_left_inj]

theorem discIndex_stable {x : ℂ} (hx : x ∈ exceptional) (σ : ℂ ≃+* ℂ) :
    discIndex (σ x) = discIndex x :=
  ((discIndex_eq_iff_conjugate_jInvariant hx (exceptional_stable hx σ)).mpr ⟨σ,map_jInvariant _ _⟩).symm

theorem discIndex_of_period {x z : ℂ} {m : ℕ} (hx : x ∈ exceptional) (hz : z ∈ primitivePoints m)
    (he : jInvariant x = J z+768) : discIndex x = m := by
  apply (conjugate_primitive_iff (mem_discIndex hx).2 hz).mp
  exact ⟨RingEquiv.refl _,add_right_cancel ((J_patch _ (Patch.covers hx.1 hx.2.1)).trans he)⟩

theorem mem_parameterPoints_iff {x : ℂ} {m : ℕ} :
    x ∈ parameterPoints m ↔ x ∈ exceptional ∧ discIndex x = m := by
  constructor
  · intro h
    exact ⟨h.1,discIndex_of_period h.1 h.2 (J_patch _ (Patch.covers h.1.1 h.1.2.1)).symm⟩
  rintro ⟨hx,rfl⟩
  exact mem_discIndex hx

theorem parameterPoints_stable {m : ℕ} {x : ℂ} (hx : x ∈ parameterPoints m) (σ : ℂ ≃+* ℂ) :
    σ x ∈ parameterPoints m := by
  rw [mem_parameterPoints_iff] at hx ⊢
  exact ⟨exceptional_stable hx.1 σ,(discIndex_stable hx.1 σ).trans hx.2⟩

/-- Transitivity on values of j of the same primitive discriminant. -/
theorem exists_conjugate_value {x z : ℂ} (hx : x ∈ exceptional) (hz : z ∈ primitivePoints (discIndex x)) :
    ∃ σ : ℂ ≃+* ℂ, jInvariant (σ x) = J z+768 := by
  obtain ⟨σ,h⟩ := conjugate_of_primitive (mem_discIndex hx).2 hz
  refine ⟨σ,?_⟩
  rw [← map_jInvariant,← J_patch _ (Patch.covers hx.1 hx.2.1),map_add,map_ofNat,h]

end
end ZilberPink.Legendre
