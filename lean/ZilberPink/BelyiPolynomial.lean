import ZilberPink.BelyiLower
import ZilberPink.BelyiCompress

/-!
# Belyi polynomials with prescribed algebraic inputs
-/

namespace ZilberPink.Belyi

open Function Set Polynomial
noncomputable section

theorem exists_polynomial (S : Finset ℂ) (hs : ∀ x ∈ S, IsAlgebraic ℚ x) :
    ∃ p : Poly, Pass p (S : Set ℂ) {0,1} := by
  classical
  let n := S.sup (fun x => (minpoly ℚ x).natDegree)
  have hd : (S : Set ℂ) ⊆ bounded (n+1) := by
    intro x hx
    exact ⟨(hs x hx).isIntegral,(Finset.le_sup (f := fun u => (minpoly ℚ u).natDegree) hx).trans (Nat.le_succ _)⟩
  obtain ⟨p,hp⟩ := rationalize n S S.finite_toSet hd
  have ht : ((fun z : ℚ => (z:ℂ)) ⁻¹' values p S).Finite :=
    (finite_values hp.1 S.finite_toSet).preimage Rat.cast_injective.injOn
  let T := insert 0 (insert 1 ht.toFinset)
  have h : Pass p S (castSet T) := by
    refine ⟨hp.1,fun z hz => ?_⟩
    obtain ⟨q,rfl⟩ := bounded_one (hp.2 hz)
    exact ⟨q,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ht.mem_toFinset.mpr hz)),rfl⟩
  obtain ⟨r,hr⟩ := compress T.card T (by simp [T]) (by simp [T]) le_rfl
  exact ⟨_,h.comp hr⟩

end
end ZilberPink.Belyi
