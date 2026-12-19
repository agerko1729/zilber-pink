import ZilberPink.CycloShear
import ZilberPink.CycloPushDegree

/-!
# A separable projection at the distinguished parameter
-/

namespace ZilberPink.CycloSpecialization

open Polynomial
noncomputable section
open scoped NumberField

private theorem separable_prod (f : ℂ → Polynomial ℂ) (S : Finset ℂ)
    (hs : ∀ x ∈ S, (f x).Separable)
    (hd : ∀ x ∈ S, ∀ z ∈ S, x ≠ z → ∀ y, (f x).eval y = 0 → (f z).eval y ≠ 0) :
    (∏ x ∈ S, f x).Separable := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x S hx ih =>
    rw [Finset.prod_insert hx]
    have hs' := ih (fun z hz => hs z (Finset.mem_insert_of_mem hz))
      (fun y hy z hz => hd y (Finset.mem_insert_of_mem hy) z (Finset.mem_insert_of_mem hz))
    refine (hs _ (Finset.mem_insert_self _ _)).mul hs' ?_
    apply (isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ _ _).mpr
    intro y
    simp only [aeval_def,Algebra.algebraMap_self,eval₂_id,eval_prod]
    rcases ne_or_eq ((f x).eval y) 0 with hy|hy
    · exact Or.inl hy
    right
    exact Finset.prod_ne_zero_iff.mpr (fun z hz =>
      hd x (Finset.mem_insert_self _ _) z (Finset.mem_insert_of_mem hz) (by rintro rfl; contradiction) y hy)

variable {E : CoeffField} {F : Polynomial (Polynomial E)} {Q R : Polynomial E}

theorem exists_simple_push (hf : F.Monic) (hq : Q.Monic) (hd : R.natDegree < Q.natDegree)
    (hQ : Q.Separable) (hs : ∀ x, Q.eval₂ (algebraMap E ℂ) x = 0 → (atValue F x).Separable) :
    ∃ b : ℕ, (atValue (push Q R (shift F b)) 0).Separable := by
  let q := Q.map (algebraMap E ℂ)
  let S : Finset ℂ := ⟨q.roots,nodup_roots hQ.map⟩
  obtain ⟨b,hb⟩ := exists_shear hf S
  refine ⟨b,?_⟩
  rw [push_product hq hd,show equation Q R 0 = q by simp [equation,q]]
  change (∏ x ∈ S, atValue (shift F b) x).Separable
  refine separable_prod _ _ (fun x hx => shift_separable b (hs x ?_)) hb
  rw [← eval_map]
  exact (mem_roots (hq.map _).ne_zero).mp hx

theorem exists_correspondence (hf : F.Monic) (hn : 0 < F.natDegree) (hi : Irreducible F)
    (hq : Q.Monic) (hd : R.natDegree < Q.natDegree) (hr : R ≠ 0) (hcop : IsCoprime Q R)
    (hQ : Q.Separable) (hs : ∀ x, Q.eval₂ (algebraMap E ℂ) x = 0 → (atValue F x).Separable) :
    ∃ b : ℕ, Correspondence (shift F b) (push Q R (shift F b)) Q R := by
  obtain ⟨b,hb⟩ := exists_simple_push hf hq hd hQ hs
  exact ⟨b,push_correspondence hq hd (shift_monic hf b) (by rwa [shift_degree])
    (shift_irreducible hi b) hr hcop hb⟩

end
end ZilberPink.CycloSpecialization
