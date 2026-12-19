import ZilberPink.RiemannModelSymmetry

/-!
# Polynomial equations for each controlled function on the cover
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

private def generic := ∏ i : S.I, (X - C (MvPolynomial.X i : MvPolynomial S.I ℂ))

private theorem insert_values (v : S.I → ℂ) :
    S.generic.map (MvPolynomial.eval v) = ∏ i, (X - C (v i)) := by
  simp only [generic,Polynomial.map_prod,Polynomial.map_sub,map_X,map_C,MvPolynomial.eval_X]

private theorem coeff_perm (k : ℕ) (v : S.I → ℂ) (e : Equiv.Perm S.I) :
    MvPolynomial.eval (v ∘ e) (S.generic.coeff k) = MvPolynomial.eval v (S.generic.coeff k) := by
  rw [← coeff_map,← coeff_map,S.insert_values,S.insert_values]
  exact congrArg (fun p : Polynomial ℂ => p.coeff k) (Equiv.prod_comp e (fun i => X - C (v i)))

theorem equation [T2Space Ω] {f : Ω → ℂ} (hf : S.Controlled f) :
    ∃ p : Polynomial (Polynomial ℂ), ∀ t, p.map (evalRingHom t.val) =
      ∏ i, (X - C (f (S.list t i))) := by
  choose q hq using fun k => S.symmetric_polynomial hf _ (S.coeff_perm k)
  refine ⟨∑ k ∈ S.generic.support, monomial k (q k),fun t => ?_⟩
  have h := S.insert_values (f ∘ S.list t)
  conv at h => lhs; rw [S.generic.as_sum_support]
  simp only [Polynomial.map_sum,map_monomial,Function.comp_apply] at h ⊢
  rw [← h]
  exact Finset.sum_congr rfl fun i _ => congrArg (monomial i) (hq i t)

theorem roots [T2Space Ω] {f : Ω → ℂ} (hf : S.Controlled f) :
    ∃ p : Polynomial (Polynomial ℂ), ∀ t w, p.eval₂ (evalRingHom t.val) w = 0 ↔
      ∃ x, π x = t ∧ f x = w := by
  obtain ⟨p,hp⟩ := S.equation hf
  refine ⟨p,fun t w => ?_⟩
  rw [← eval_map,hp]
  simp only [eval_prod,eval_sub,eval_X,eval_C,Finset.prod_eq_zero_iff,Finset.mem_univ,true_and,sub_eq_zero]
  constructor
  · rintro ⟨i,hi⟩
    exact ⟨_,S.list_proj t i,hi.symm⟩
  rintro ⟨x,hx,hf⟩
  obtain ⟨i,rfl⟩ := S.list_surj hx
  exact ⟨i,hf.symm⟩

end Sheets

end
end ZilberPink.RiemannCover
