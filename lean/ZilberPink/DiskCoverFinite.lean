import ZilberPink.DiskLiftEmbeddings
import ZilberPink.ComplexRational

/-!
# Finite degree from a finite set of embeddings over a complex base point
-/

namespace ZilberPink.Precision.DiskMoments

open Coordinates DiskObstruction
noncomputable section

namespace FieldCover

variable {k L H : Type} [Field k] [Field L] [Algebra k L]

variable [Algebra k ℂ]

theorem algebraic_of_finite [Finite (L →ₐ[k] ℂ)] (φ : L →ₐ[k] ℂ) : Algebra.IsAlgebraic k L := by
  refine ⟨fun x => ?_⟩
  rw [← isAlgebraic_algHom_iff φ φ.injective]
  by_contra hn
  obtain ⟨σ,hσ⟩ := exists_complex_algAut_translate hn
  have he (n : ℕ) : (σ^n) (φ x) = φ x + (n:ℂ) := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ,AlgEquiv.mul_apply,hσ,map_add,map_one,ih,Nat.cast_succ,add_assoc]
  let f : ℕ → L →ₐ[k] ℂ := fun n => (σ^n).toAlgHom.comp φ
  have hf : Function.Injective f := by
    intro i j h
    have h' : (σ^i) (φ x) = (σ^j) (φ x) := DFunLike.congr_fun h x
    rw [he,he] at h'
    exact Nat.cast_injective (add_left_cancel h')
  exact (Set.infinite_range_of_injective hf) (Set.toFinite _)

theorem finite_of_embeddings [CharZero k] [Finite (L →ₐ[k] ℂ)] (φ : L →ₐ[k] ℂ) :
    FiniteDimensional k L := by
  classical
  have := algebraic_of_finite φ
  have hb (F : IntermediateField k L) [FiniteDimensional k F] : Module.finrank k F ≤ Nat.card (L →ₐ[k] ℂ) := by
    have := Algebra.IsAlgebraic.tower_top (K:=k) F (A:=L)
    rw [← AlgHom.card k F ℂ,← Nat.card_eq_fintype_card]
    refine Nat.card_le_card_of_surjective (fun σ : L →ₐ[k] ℂ => σ.restrictDomain F) ?_
    exact IsAlgClosed.surjective_restrictDomain_of_isAlgebraic
  let s := {m | ∃ F : IntermediateField k L, FiniteDimensional k F ∧ Module.finrank k F = m}
  have hs : s.Finite := (Set.finite_Iic (Nat.card (L →ₐ[k] ℂ))).subset (by
    rintro _ ⟨F,hF,rfl⟩
    letI := hF
    exact hb F)
  have hn : s.Nonempty := ⟨_,⊥,inferInstance,rfl⟩
  obtain ⟨m,⟨F,hF,hm⟩,hmax⟩ := hs.exists_maximal hn
  letI := hF
  refine FiniteDimensional.of_surjective F.val.toLinearMap ?_
  intro x
  let G := IntermediateField.adjoin k {x}
  have : FiniteDimensional k G := IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x)
  have ht : Module.finrank k (F ⊔ G : IntermediateField k L) ∈ s := ⟨F⊔G,inferInstance,rfl⟩
  have hEq : F = F ⊔ G := IntermediateField.eq_of_le_of_finrank_le le_sup_left (by
    rw [hm]
    exact le_of_not_gt fun h => h.not_ge (hmax ht h.le))
  have h : G ≤ F := hEq.symm ▸ le_sup_right
  exact ⟨⟨x,h (IntermediateField.subset_adjoin _ _ (Set.mem_singleton _))⟩,rfl⟩

end FieldCover
end
end ZilberPink.Precision.DiskMoments
