import ZilberPink.IntegralSpan
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Recognizing complex spans by integral relations

For sets invariant under field automorphisms, equality
of integral linear relations suffices to identify their
complex linear spans.
-/

namespace ZilberPink.FixedSpan

open Module Set
noncomputable section

variable {I : Type} [Fintype I]

private def relations (S : Set (I → ℂ)) : Submodule ℂ (Matrix I Unit ℂ) where
  carrier := {v | ∀ x ∈ S, ∑ i, x i * v i () = 0}
  zero_mem' := by simp
  add_mem' hv hu x hx := by simp only [Matrix.add_apply,mul_add,Finset.sum_add_distrib,hv x hx,hu x hx,add_zero]
  smul_mem' c v hv x hx := by
    simp only [Matrix.smul_apply,smul_eq_mul,mul_left_comm _ c,← Finset.mul_sum,hv x hx,mul_zero]

variable {S T : Set (I → ℂ)}

private theorem map_relation (hS : ∀ σ : ℂ ≃+* ℂ, ∀ x ∈ S, σ ∘ x ∈ S)
    (σ : ℂ ≃+* ℂ) (v : Matrix I Unit ℂ) (hv : v ∈ relations S) : v.map σ ∈ relations S := by
  intro x hx
  have he := congrArg σ (hv _ (hS σ.symm x hx))
  simpa only [Matrix.map_apply,map_sum,map_mul,Function.comp_apply,RingEquiv.apply_symm_apply,map_zero] using he

theorem span_le_of_integral_relations (hS : ∀ σ : ℂ ≃+* ℂ, ∀ x ∈ S, σ ∘ x ∈ S)
    (h : ∀ v : I → ℤ, (∀ x ∈ S, dotProduct x (fun i => (v i:ℂ)) = 0) →
      ∀ x ∈ T, dotProduct x (fun i => (v i:ℂ)) = 0) : Submodule.span ℂ T ≤ Submodule.span ℂ S := by
  classical
  obtain ⟨_,b,_,hb,hi⟩ := integral_basis (relations S) (map_relation hS)
  have he : relations S ≤ relations T := by
    rw [← hb,Submodule.span_le]
    rintro _ ⟨j,rfl⟩
    choose v hv using fun i => hi j i ()
    have hj : b j ∈ relations S := hb ▸ Submodule.subset_span (Set.mem_range_self j)
    have hs : ∀ x ∈ S, dotProduct x (fun i => (v i:ℂ)) = 0 := by
      intro x hx
      simpa only [dotProduct,hv] using hj x hx
    intro x hx
    simpa only [dotProduct,hv] using h v hs x hx
  apply Subspace.dualAnnihilator_le_dualAnnihilator_iff.mp
  intro f hf
  obtain ⟨v,rfl⟩ := (dotProductEquiv ℂ I).surjective f
  have hv : (fun i _ => v i) ∈ relations S := by
    intro x hx
    change dotProduct x v = 0
    rw [dotProduct_comm]
    exact (Submodule.mem_dualAnnihilator _).mp hf x (Submodule.subset_span hx)
  apply (Submodule.mem_dualAnnihilator _).mpr
  change Submodule.span ℂ T ≤ ((dotProductEquiv ℂ I) v).ker
  refine Submodule.span_le.mpr fun x hx => ?_
  change dotProduct v x = 0
  rw [dotProduct_comm]
  exact he hv x hx

theorem span_eq_of_integral_relations (hS : ∀ σ : ℂ ≃+* ℂ, ∀ x ∈ S, σ ∘ x ∈ S)
    (hT : ∀ σ : ℂ ≃+* ℂ, ∀ x ∈ T, σ ∘ x ∈ T)
    (h : ∀ v : I → ℤ, (∀ x ∈ S, dotProduct x (fun i => (v i:ℂ)) = 0) ↔
      ∀ x ∈ T, dotProduct x (fun i => (v i:ℂ)) = 0) : Submodule.span ℂ S = Submodule.span ℂ T :=
  le_antisymm (span_le_of_integral_relations hT fun v => (h v).mpr) (span_le_of_integral_relations hS fun v => (h v).mp)

end
end ZilberPink.FixedSpan
