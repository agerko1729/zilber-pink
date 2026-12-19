import ZilberPink.OrbitPacketsTranslate
import ZilberPink.UFComponents

/-!
# Placing a generic arithmetic fiber above an arbitrary open set

Dominance can be tested using the entire contracted variety, even if
different complex components supply the lifts in the open set.
-/

namespace ZilberPink.Precision.DiskMoments.FieldCover.Affine

open Coordinates Separation MvPolynomial Set
noncomputable section

variable {n q : ℕ} (E : CoeffField) (P : PrimeChart.Spec q)

theorem ev_zeros {v : Vec q} (hv : v ∈ Zeros E P) :
    ∃ σ : Ring E P →ₐ[E] ℂ, σ ∘ coord E P = v := by
  let f : Poly E q →ₐ[E] ℂ := aeval v
  have h (p) (hp : p ∈ ideal E P) : f p = 0 := hv p hp
  refine ⟨Ideal.Quotient.liftₐ _ f h,funext fun i => ?_⟩
  exact (AlgHom.congr_fun (Ideal.Quotient.liftₐ_comp _ f h) (X i)).trans (aeval_X _ _)

variable (π : Fin n → Fin q) {U : Set (Vec n)}

theorem generic_injective (ho : IsOpen U) (hu : U.Nonempty)
    (hl : ∀ t ∈ U, ∃ y ∈ Zeros E P, y ∘ π = t) {v : Vec q} (hg : Generic E P v) :
    Function.Injective (aeval (v ∘ π) : Poly E n →ₐ[E] ℂ) := by
  refine (injective_iff_map_eq_zero _).mpr fun p hp => ?_
  have h : rename π p ∈ ideal E P := (hg _).mp (by rw [eval₂_rename]; exact hp)
  by_contra hn
  have he : MvPolynomial.map (algebraMap E ℂ) p ≠ 0 := fun h =>
    hn (MvPolynomial.map_injective _ (algebraMap E ℂ).injective (h.trans (map_zero _).symm))
  obtain ⟨z,hz⟩ := hu
  obtain ⟨t,ht,ht'⟩ := ((PrimeChart.frequently_eval_ne he z).and_eventually (ho.mem_nhds hz)).exists
  obtain ⟨w,hw,rfl⟩ := hl t ht'
  exact ht (by rw [eval_map,← eval₂_rename]; exact hw _ h)

theorem generic_embedding [NumberField E] (hE : Gaussian.field ≤ E) (ho : IsOpen U) (hu : U.Nonempty)
    (hl : ∀ t ∈ U, ∃ y ∈ Zeros E P, y ∘ π = t) :
    ∃ σ : Ext E P →+* ℂ, (∀ a, σ (constants E P a) = (a:ℂ)) ∧ σ ∘ point E P ∘ π ∈ U := by
  obtain ⟨v,⟨hv,-⟩,hg⟩ := exists_generic E P isOpen_univ (by simpa using PrimeChart.locus_nonempty P)
  obtain ⟨u,hu',he⟩ := map_of_generic E P hv hg
  obtain ⟨τ,hτ,ht⟩ := move_independent E hE _ (generic_injective E P π ho hu hl hg) ho hu
  refine ⟨τ.toRingHom.comp u,fun a => (congrArg τ (hu' a)).trans (hτ a),?_⟩
  change τ ∘ (u ∘ point E P) ∘ π ∈ U
  rwa [he]

end
end ZilberPink.Precision.DiskMoments.FieldCover.Affine
