import ZilberPink.CycloPush
import ZilberPink.CycloUnramified

/-!
# The degree and power irreducibility of a projection
-/

namespace ZilberPink.CycloSpecialization

open Polynomial
noncomputable section
open scoped NumberField

variable {E : CoeffField} {F : Polynomial (Polynomial E)}

private theorem monic_of_values {d : ℕ} (h : ∀ t, IsMonicOfDegree (atValue F t) d) :
    IsMonicOfDegree F d := by
  have H (i : ℕ) (a : Polynomial E) (ha : ∀ t, (atValue F t).coeff i = a.eval₂ (algebraMap E ℂ) t) :
      F.coeff i = a := by
    apply Polynomial.map_injective _ (algebraMap E ℂ).injective
    apply Polynomial.funext
    intro t
    rw [eval_map,eval_map,← ha,atValue,coeff_map]
    rfl
  refine (isMonicOfDegree_iff _ _).mpr ⟨natDegree_le_iff_coeff_eq_zero.mpr fun i hi => H i 0 ?_,H d 1 ?_⟩
  · intro t
    rw [eval₂_zero]
    exact coeff_eq_zero_of_natDegree_lt ((h t).natDegree_eq.trans_lt hi)
  intro t
  rw [eval₂_one,← (h t).natDegree_eq]
  exact (h t).monic.coeff_natDegree

private theorem degree_product (hf : F.Monic) (S : Multiset ℂ) :
    IsMonicOfDegree ((S.map (atValue F)).prod) (S.card*F.natDegree) := by
  induction S using Multiset.induction_on with
  | empty => simp
  | @cons x S ih =>
    have h : IsMonicOfDegree (atValue F x) F.natDegree := ⟨hf.natDegree_map _,hf.map _⟩
    rw [Multiset.map_cons,Multiset.prod_cons,Multiset.card_cons,add_mul,one_mul,add_comm]
    exact h.mul ih

variable {Q R : Polynomial E} (hq : Q.Monic) (hd : R.natDegree < Q.natDegree) (hf : F.Monic)
include hq hd hf

theorem push_degree : IsMonicOfDegree (push Q R F) (Q.natDegree*F.natDegree) := by
  apply monic_of_values
  intro t
  rw [push_product hq hd,← (equation_degree hq hd t).natDegree_eq,(IsAlgClosed.splits (equation Q R t)).natDegree_eq_card_roots]
  exact degree_product hf _

theorem push_correspondence (hn : 0 < F.natDegree) (hi : Irreducible F)
    (hr : R ≠ 0) (hcop : IsCoprime Q R) (hs : (atValue (push Q R F) 0).Separable) :
    Correspondence F (push Q R F) Q R := by
  have hb := push_degree hq hd hf
  refine ⟨hf,hn,hi,hr,hb.monic,?_,hs,?_,?_⟩
  · rw [hb.natDegree_eq]; exact Nat.mul_pos (by omega) hn
  · intro x y t hx hy
    exact (push_root hq hd F y t).mpr ⟨x,(equation_root _ _ _ _).mpr hx,hy⟩
  intro y hy
  obtain ⟨x,hx,hf⟩ := (push_root hq hd F y 0).mp hy
  have he : Q.eval₂ (algebraMap E ℂ) x = 0 := by rw [← (equation_root _ _ _ _).mp hx,mul_zero]
  refine ⟨x,?_,he,hf⟩
  intro hv
  obtain ⟨p,q,h⟩ := hcop
  have hu := congrArg (fun f : Polynomial E => f.eval₂ (algebraMap E ℂ) x) h
  simp [eval₂_add,eval₂_mul,he,hv] at hu

end
end ZilberPink.CycloSpecialization
