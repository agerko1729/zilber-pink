import ZilberPink.CycloSpecialization
import ZilberPink.ClusterSet

/-!
# Charging only the conjugates over the coefficient field

The compositum with a prime cyclotomic field
can have smaller degree if the fields intersect.
The count uses the relative minimal polynomial.
-/

namespace ZilberPink.Precision.LineApprox.LocalPacket.Cluster

open Polynomial
noncomputable section
open scoped NumberField

open Separation
open CycloSpecialization (join field)

variable {E : CoeffField} [NumberField E] {p : ℕ} {ζ : ℂ}

theorem join_bound {f : Polynomial E} (hf : f.Monic) (hζ : (view f).eval ζ = 0) :
    Module.finrank ℚ (join E ζ) ≤ Module.finrank ℚ E * f.natDegree := by
  obtain ⟨J,hJ,hE,hζ,hb⟩ := Energy.Characters.Equation.field_of_root hf (by rw [← eval_map]; exact hζ)
  letI := hJ
  have he : join E ζ ≤ J := sup_le hE (IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hζ))
  let φ := IntermediateField.inclusion he
  exact (LinearMap.finrank_le_finrank_of_injective (f:=φ.toLinearMap) φ.injective).trans hb

theorem conjugate_parameters (E : CoeffField) [NumberField E] (hp : Nat.Prime p) (hζ : IsPrimitiveRoot ζ p) :
    ∃ S : Finset ℂ, ζ ∈ S ∧
      (∀ ξ ∈ S, IsPrimitiveRoot ξ p ∧ Module.finrank ℚ (join E ξ) ≤ Module.finrank ℚ E * S.card) ∧
      ∀ ξ ∈ S, ∀ u ∈ S, ∃ τ : ℂ ≃+* ℂ, (∀ a : E, τ (a:ℂ) = a) ∧ τ ξ = u := by
  have h : IsIntegral E ζ := (hζ.isIntegral hp.pos).tower_top
  let f := minpoly E ζ
  have hm : f.Monic := minpoly.monic h
  have hi : Irreducible f := minpoly.irreducible h
  let S : Finset ℂ := ⟨(view f).roots,nodup_roots hi.separable.map⟩
  have hc : S.card = f.natDegree := (IsAlgClosed.splits (view f)).natDegree_eq_card_roots.symm.trans (hm.natDegree_map _)
  have hz : (view f).eval ζ = 0 := by rw [view,eval_map]; exact minpoly.aeval E ζ
  have hs (u : ℂ) : u ∈ S ↔ (view f).eval u = 0 := mem_roots (hm.map _).ne_zero
  refine ⟨S,(hs _).mpr hz,?_,fun ξ hξ u hu => aut_root hi ((hs _).mp hξ) ((hs _).mp hu)⟩
  intro ξ hξ
  obtain ⟨τ,_,hτ⟩ := aut_root hi hz ((hs _).mp hξ)
  refine ⟨?_,by rw [hc]; exact join_bound hm ((hs _).mp hξ)⟩
  rw [← hτ]
  exact hζ.map_of_injective τ.injective

end
end ZilberPink.Precision.LineApprox.LocalPacket.Cluster
