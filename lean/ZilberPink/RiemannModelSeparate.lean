import ZilberPink.RiemannModelDiscriminant

/-!
# Finitely many functions distinguish points over every parameter
-/

namespace ZilberPink.RiemannCover

open Function Set Filter
open scoped Topology
noncomputable section

open PathCover Energy
namespace Sheets
variable {Ω : Type} [TopologicalSpace Ω] {P : Finset ℂ} {π : Ω → punctured P}
    (S : Sheets π)

def HasSeparators : Prop := ∀ x, ∃ f : Ω → ℂ, S.Controlled f ∧ f x = 1 ∧
  ∀ y, π y = π x → y ≠ x → f y = 0

structure CoordinatesOn (d : ℕ) where
  v : Ω → Fin d → ℂ
  controlled : ∀ j, S.Controlled (fun x => v x j)
  separates : ∀ x y, π x = π y → v x = v y → x = y

theorem separates_one (h : S.HasSeparators) (t : punctured P) :
    ∃ f : Ω → ℂ, S.Controlled f ∧ Injective (f ∘ S.list t) := by
  classical
  choose b hb hi hz using fun i => h (S.list t i)
  let p := ∑ i : S.I, MvPolynomial.C (i.val : ℂ) * MvPolynomial.X i
  let f := fun x => MvPolynomial.eval (fun i => b i x) p
  have he (j : S.I) : (f ∘ S.list t) j = (j.val : ℂ) := by
    simp only [Function.comp_apply,f,p,map_sum,map_mul,MvPolynomial.eval_C,MvPolynomial.eval_X]
    rw [Finset.sum_eq_single j,hi,mul_one]
    · intro k _ hk
      rw [hz k _ ((S.list_proj t j).trans (S.list_proj t k).symm) ((S.list_inj t).ne hk.symm),mul_zero]
    simp
  refine ⟨f,Controlled.polynomial hb p,fun i j e => Fin.ext ?_⟩
  rw [he,he] at e
  exact Nat.cast_injective e

theorem exists_distinct_coordinates [T2Space Ω] (h : S.HasSeparators) :
    ∃ d, ∃ F : S.CoordinatesOn d, ∀ t, ∃ k, Injective (fun i => F.v (S.list t i) k) := by
  classical
  obtain ⟨z,hz⟩ := P.finite_toSet.exists_notMem
  let t : punctured P := ⟨z,hz⟩
  choose f hf he using S.separates_one h
  let T := insert t {s | ¬ Injective (f t ∘ S.list s)}
  have ht : T.Finite := (S.bad_finite (hf t) t (he t)).insert t
  letI := ht.fintype
  let e := (Fintype.equivFin T).symm
  let v := fun y j => f (e j).val y
  have h₁ (s : punctured P) : ∃ k, Injective (fun i => v (S.list s i) k) := by
    obtain ⟨u,hu⟩ : ∃ u : T, Injective (f u.val ∘ S.list s) := by
      by_cases hb : Injective (f t ∘ S.list s)
      · exact ⟨⟨t,mem_insert _ _⟩,hb⟩
      exact ⟨⟨s,mem_insert_of_mem _ hb⟩,he s⟩
    obtain ⟨j,rfl⟩ := e.surjective u
    exact ⟨j,hu⟩
  refine ⟨_,⟨v,fun j => hf (e j).val,fun x y hxy hv => ?_⟩,h₁⟩
  obtain ⟨j,hu⟩ := h₁ (π x)
  obtain ⟨a,ha⟩ := S.list_surj (rfl : π x = π x)
  obtain ⟨b,hb⟩ := S.list_surj hxy.symm
  have hab : a = b := hu (by simpa only [ha,hb] using congrFun hv j)
  exact ha.symm.trans ((congrArg _ hab).trans hb)

theorem exists_coordinates [T2Space Ω] (h : S.HasSeparators) :
    ∃ d, Nonempty (S.CoordinatesOn d) := by
  obtain ⟨d,F,_⟩ := S.exists_distinct_coordinates h
  exact ⟨d,⟨F⟩⟩

end Sheets

end
end ZilberPink.RiemannCover
