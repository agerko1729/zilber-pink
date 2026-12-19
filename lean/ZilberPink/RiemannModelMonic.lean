import ZilberPink.RiemannModelNorm

/-!
# Integrality of each coordinate over the polynomial ring of the parameter
-/

namespace ZilberPink.RiemannCover

open Function Set Filter
open scoped Topology
noncomputable section

open PathCover Energy
namespace Sheets
variable {Ω : Type} [TopologicalSpace Ω] {P : Finset ℂ} {π : Ω → punctured P}
    (S : Sheets π)

open Polynomial

theorem monic_of_fibers {q : Polynomial (Polynomial ℂ)}
    (h : ∀ t : punctured P, (q.map (evalRingHom t.val)).Monic) : q.Monic := by
  by_contra hn
  let b := q.leadingCoeff
  have hb : b - 1 ≠ 0 := sub_ne_zero.mpr hn
  obtain ⟨z,hz⟩ := (P ∪ b.roots.toFinset ∪ (b-1).roots.toFinset).finite_toSet.exists_notMem
  simp only [Finset.mem_coe,Finset.mem_union,not_or,Multiset.mem_toFinset] at hz
  have hm := h ⟨z,hz.1.1⟩
  have hq : q ≠ 0 := fun he => hm.ne_zero (by rw [he,Polynomial.map_zero])
  have hc : b.eval z ≠ 0 := fun he => hz.1.2 ((mem_roots (leadingCoeff_ne_zero.mpr hq)).mpr he)
  have hd := natDegree_map_of_leadingCoeff_ne_zero (evalRingHom z) (p := q) hc
  change (q.map (evalRingHom z)).coeff (q.map (evalRingHom z)).natDegree = 1 at hm
  rw [hd,coeff_map] at hm
  have he : b.eval z = 1 := hm
  exact hz.2 ((mem_roots hb).mpr (by simp [IsRoot,he]))

theorem monic_equation [T2Space Ω] {f : Ω → ℂ} (hf : S.Controlled f) :
    ∃ p : Polynomial (Polynomial ℂ), p.Monic ∧ ∀ x, p.eval₂ (evalRingHom (π x).val) (f x) = 0 := by
  obtain ⟨p,hp⟩ := S.equation hf
  have h (t : punctured P) : (p.map (evalRingHom t.val)).Monic := by
    rw [hp]
    exact monic_prod_X_sub_C _ _
  refine ⟨p,monic_of_fibers h,fun x => ?_⟩
  rw [← eval_map,hp,eval_prod]
  obtain ⟨i,hi⟩ := S.list_surj (rfl : π x = π x)
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

end Sheets

end
end ZilberPink.RiemannCover
