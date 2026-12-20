import ZilberPink.AKTest
import ZilberPink.CMHeightScalar

/-!
# Equations on algebraic tuples

A fixed complex polynomial system, restricted to algebraic tuples,
has a fixed finite system of equations over the algebraic numbers.
-/

namespace ZilberPink.Precision

open Set MvPolynomial Coordinates Separation
noncomputable section

local notation "K" => algebraicClosure ℚ ℂ
local notation "ι" => algebraMap K ℂ

theorem exists_tests_on_algebraic_tuples {n : ℕ} (E : Set (JetRing n)) :
    ∃ F : Finset (JetRing n), (∀ q ∈ F, ∀ i, IsAlgebraic ℚ (q.coeff i)) ∧
      ∀ t : Vec n, (∀ i, IsAlgebraic ℚ (t i)) →
        ((∀ p ∈ E, eval t p = 0) ↔ ∀ q ∈ F, eval t q = 0) := by
  classical
  let V : Set (MvPolynomial (Fin n) K) := {q | ∀ z : Fin n → K,
    (∀ p ∈ E, eval (ι ∘ z) p = 0) → eval z q = 0}
  obtain ⟨G,hG,he⟩ := (Submodule.fg_span_iff_fg_span_finset_subset V).mp
    (IsNoetherian.noetherian (Ideal.span V))
  refine ⟨G.image (MvPolynomial.map ι),?_,fun t ht => ?_⟩
  · intro q hq i
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hq
    rw [coeff_map]
    exact mem_algebraicClosure_iff.mp (p.coeff i).property
  let z : Fin n → K := fun i => ⟨t i,mem_algebraicClosure_iff.mpr (ht i)⟩
  have hv (q : MvPolynomial (Fin n) K) : eval t (MvPolynomial.map ι q) = ι (eval z q) := by
    change eval (ι ∘ z) (MvPolynomial.map ι q) = ι (eval z q)
    rw [eval_map,← eval₂_comp]
  constructor
  · intro h q hq
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hq
    rw [hv,hG hp z h,map_zero]
  intro h p hp
  have hV : Ideal.span V ≤ RingHom.ker (eval z) := by
    refine he.le.trans (Submodule.span_le.mpr fun q hq => ?_)
    have hh := h _ (Finset.mem_image_of_mem _ hq)
    rw [hv] at hh
    exact (map_eq_zero_iff _ (ι).injective).mp hh
  apply (Module.forall_dual_apply_eq_zero_iff K _).mp
  intro f
  obtain ⟨q,hq,_⟩ := Arithmetic.exists_diffTest_of_linear f p
  have hm : q ∈ V := fun w hw => by rw [hq,hw p hp,map_zero]
  exact (hq z).symm.trans (hV (Ideal.subset_span hm))

end
end ZilberPink.Precision
