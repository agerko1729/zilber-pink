import ZilberPink.ABRMonomial
import ZilberPink.ABTVolume

/-!
# Tensor entries in the integral polynomial quotient

The padded coordinates are zero or monomials, and
include every monomial of bounded degree.
-/

namespace ZilberPink.Coordinates.Jets

open Tensor Module Set MvPolynomial
noncomputable section

variable {r : ℕ} (G : Set (Mat r)) (d : ℕ)
local notation "I" => Slot r d × Slot r d

private theorem slot_monomial (i j : Slot r d) :
    (∀ T : Mat r, act d T i j = 0) ∨
    ∃ e : Fin (r*r) →₀ ℕ, e.degree ≤ d ∧ ∀ T : Mat r, act d T i j = eval (EndHodge.pack T) (monomial e 1) := by
  classical
  induction d with
  | zero => exact Or.inr ⟨0,by simp,by simp [act]⟩
  | succ d ih =>
    have h (T : Mat r) : act (d+1) T i j = pad T (i 0) (j 0) * act d T (Fin.tail i) (Fin.tail j) :=
      Fin.prod_univ_succ _
    rcases ih (Fin.tail i) (Fin.tail j) with hz | ⟨e,he,hf⟩
    · exact Or.inl fun T => by rw [h,hz,mul_zero]
    cases hi : i 0 <;> cases hj : j 0
    · exact Or.inr ⟨e,he.trans (Nat.le_succ _),fun T => by rw [h,hi,hj,pad,one_mul,hf]⟩
    · exact Or.inl fun T => by simp [h,hi,hj,pad]
    · exact Or.inl fun T => by simp [h,hi,hj,pad]
    rename_i a b
    let k := finProdFinEquiv (a,b)
    refine Or.inr ⟨Finsupp.single k 1 + e,?_,fun T => ?_⟩
    · rw [map_add,Finsupp.degree_single]; omega
    rw [monomial_single_add,pow_one,eval_mul,eval_X,h,hi,hj,pad,hf]
    simp [k,EndHodge.pack]

def slotOn (s : I) : groupPolynomials G d :=
  ⟨fun T => act d T.val s.1 s.2,by
    rcases slot_monomial d s.1 s.2 with h | ⟨e,he,h⟩
    · have hz : (fun T : G => act d T.val s.1 s.2) = 0 := funext fun T => h T.val
      rw [hz]; exact Submodule.zero_mem _
    have ht : (fun T : G => act d T.val s.1 s.2) = (monomialOn G d ⟨e,he⟩).val := funext fun T => h T.val
    rw [ht]; exact Subtype.property _⟩

theorem slotOn_cases (s : I) : slotOn G d s = 0 ∨ ∃ j, slotOn G d s = monomialOn G d j := by
  rcases slot_monomial d s.1 s.2 with h | ⟨e,he,h⟩
  · exact Or.inl (Subtype.ext (funext fun T => h T.val))
  exact Or.inr ⟨⟨e,he⟩,Subtype.ext (funext fun T => h T.val)⟩

theorem slotOn_integral (s : I) : slotOn G d s ∈ integralPolynomials G d := by
  rcases slotOn_cases G d s with h | ⟨j,h⟩
  · rw [h]; exact Submodule.zero_mem _
  rw [h]; exact Submodule.subset_span (mem_range_self _)

theorem span_slotOn : Submodule.span ℂ (range (slotOn G d)) = ⊤ := by
  apply top_unique
  rw [← span_monomialOn G d]
  apply Submodule.span_mono
  rintro _ ⟨e,rfl⟩
  obtain ⟨i,j,h⟩ := monomial_slot d e.val e.property
  exact ⟨(i,j),Subtype.ext (funext fun T => (h T.val).symm)⟩

end
end ZilberPink.Coordinates.Jets
