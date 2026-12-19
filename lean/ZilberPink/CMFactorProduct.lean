import ZilberPink.CMTriangular
import ZilberPink.CMGeneratorIntegral

/-!
# A nonsquare modular product has a unit leading term
-/

namespace ZilberPink.Legendre

open Function Set Filter
open scoped Topology
noncomputable section

namespace Delta

open CM

def factor (x : ℕ × ℕ × ℕ) (z : ℂ) : ℂ := J z - J (triangle x.1 x.2.1 x.2.2 z)

theorem term_product {N : ℕ} (hN : 0 < N) (hn : ∀ i : ℕ, i*i ≠ N)
    (t : Finset (ℕ × ℕ × ℕ)) (he : ∀ x ∈ t, x.1 * x.2.2 = N) :
    ∃ n c, Term (Q N) n (fun z => ∏ x ∈ t, factor x z) c ∧ c ≠ 0 ∧ c⁻¹ ∈ O := by
  induction t using Finset.induction_on with
  | empty => exact ⟨0,1,Term.const O.one_mem,one_ne_zero,by simp⟩
  | insert x t hx ih =>
    obtain ⟨n,c,ht,hc,hi⟩ := ih (fun y hy => he y (Finset.mem_insert_of_mem hy))
    obtain ⟨k,b,hb,hb',hj⟩ := term_triangle hN hn x.2.1 (he x (Finset.mem_insert_self ..))
    refine ⟨k+n,b*c,?_,mul_ne_zero hb' hc,?_⟩
    · simp only [Finset.prod_insert hx]
      exact hb.mul ht
    rw [mul_inv_rev]
    exact O.mul_mem hi hj

end Delta
end
end ZilberPink.Legendre
