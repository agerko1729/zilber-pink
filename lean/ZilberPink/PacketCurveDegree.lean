import ZilberPink.PacketCurveMass
import ZilberPink.ArithmeticAutomorphism

/-!
# Bounding the degree by the number of allowed lifts

Conjugates under the automorphisms fixing the
base field bound the extension needed to carry
an entire tuple of auxiliary coordinates.
-/

namespace ZilberPink.Precision.LineApprox.LocalPacket.Cluster.Curve

open Separation Coordinates Polynomial
noncomputable section
open scoped NumberField
open CycloSpecialization (atValue)

variable {n : ℕ} {E : CoeffField} [NumberField E]

theorem field_of_orbit {x : Vec n} {S : Finset (Vec n)}
    (h : ∀ σ : ℂ ≃+* ℂ, (∀ a : E, σ (a:ℂ) = a) → σ ∘ x ∈ S) :
    ∃ (J : CoeffField) (_ : NumberField J), E ≤ J ∧ (∀ i, x i ∈ J) ∧
      Module.finrank ℚ J ≤ Module.finrank ℚ E * S.card := by
  classical
  have ha (i) : IsIntegral ℚ (x i) := by
    apply IsAlgebraic.isIntegral
    apply algebraic_of_finite_orbit
    refine (S.finite_toSet.image (fun v => v i)).subset ?_
    rintro _ ⟨σ,rfl⟩
    have he (a : E) : σ (a:ℂ) = a := σ.fix (IsAlgebraic.algHom E.val (Algebra.IsAlgebraic.isAlgebraic a))
    exact ⟨σ ∘ x,h σ.toRingEquiv he,rfl⟩
  let I := (E : Set ℂ) ∪ Set.range x
  let J := IntermediateField.adjoin ℚ I
  have hE : E ≤ J := fun _ hv => IntermediateField.subset_adjoin _ _ (Or.inl hv)
  have hx (i) : x i ∈ J := IntermediateField.subset_adjoin _ _ (Or.inr ⟨i,rfl⟩)
  letI : FiniteDimensional ℚ J := by
    letI := (Set.finite_range x).to_subtype
    letI : FiniteDimensional ℚ (IntermediateField.adjoin ℚ (Set.range x)) :=
      IntermediateField.finiteDimensional_adjoin (by rintro _ ⟨i,rfl⟩; exact ha i)
    unfold J I
    rw [IntermediateField.adjoin_union,IntermediateField.adjoin_self]
    infer_instance
  letI : NumberField J := NumberField.of_module_finite ℚ J
  let T := {σ : J →+* ℂ // σ.comp (IntermediateField.inclusion hE).toRingHom = algebraMap E ℂ}
  let v := fun (σ : T) i => σ.val ⟨x i,hx i⟩
  have he (σ : T) (a : E) : σ.val ⟨a.val,hE a.property⟩ = a := DFunLike.congr_fun σ.property a
  have hv (σ : T) : v σ ∈ S := by
    obtain ⟨τ,hτ⟩ := aut_embeddings (algebraMap J ℂ) σ.val
    have he' (a : E) : τ (a:ℂ) = a := (hτ ⟨a.val,hE a.property⟩).trans (he σ a)
    rw [show v σ = τ ∘ x from funext fun i => (hτ ⟨x i,hx i⟩).symm]
    exact h τ he'
  let g : T → S := fun σ => ⟨v σ,hv σ⟩
  have hg : Function.Injective g := by
    intro σ τ hst
    have hh : v σ = v τ := congrArg Subtype.val hst
    apply Subtype.ext
    have hf : σ.val.toRatAlgHom = τ.val.toRatAlgHom := by
      apply IntermediateField.adjoin_algHom_ext ℚ
      intro a ha
      rcases ha with ha|⟨i,rfl⟩
      · exact (he σ ⟨a,ha⟩).trans (he τ ⟨a,ha⟩).symm
      exact congrFun hh i
    exact congrArg AlgHom.toRingHom hf
  refine ⟨J,inferInstance,hE,hx,?_⟩
  have hc : Nat.card T ≤ S.card := by simpa using Nat.card_le_card_of_injective g hg
  rw [← NumberField.Embeddings.card J ℂ,← Nat.card_eq_fintype_card,← count_embedding hE (algebraMap E ℂ),mul_comm]
  exact Nat.mul_le_mul_left _ hc

end
end ZilberPink.Precision.LineApprox.LocalPacket.Cluster.Curve
