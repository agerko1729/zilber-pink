import ZilberPink.CycloPull
import ZilberPink.CycloExponents

/-!
# Excluding sparse factorizations at large prime conductors
-/

namespace ZilberPink.CycloSpecialization

open Polynomial
noncomputable section
open scoped NumberField

variable {E : CoeffField} {F : Polynomial (Polynomial E)}

theorem exists_width (F : Polynomial (Polynomial E)) : ∃ D, Width D F := by
  classical
  let D := F.support.sup (fun i => (F.coeff i).natDegree)
  refine ⟨D,fun i => ?_⟩
  rcases eq_or_ne (F.coeff i) 0 with h|h
  · simp [h]
  exact Finset.le_sup (f:=fun i => (F.coeff i).natDegree) (mem_support_iff.mpr h)

private theorem compression_bound {p d D k t : ℕ} (hk : k ≤ t)
    (hp : 2*(d*(4+D*t)+1) < p) : d*(4*(p/(8*d)+1)+D*k) < p-1 := by
  have h₁ : 2*(d*(4*(p/(8*d)))) ≤ p := calc
    _ = (p/(8*d))*(8*d) := by ring
    _ ≤ _ := Nat.div_mul_le_self _ _
  have h₂ : d*(4+D*k) ≤ d*(4+D*t) := by gcongr
  rw [show d*(4*(p/(8*d)+1)+D*k) = d*(4*(p/(8*d)))+d*(4+D*k) by ring]
  omega

theorem exclude_sparse [NumberField E] (hm : F.Monic) (hi : ∀ k : ℕ, 0 < k → Irreducible (pull F k))
    (b : ℕ) : ∃ P : ℕ, ∀ p > P, Nat.Prime p → ∀ ζ : ℂ, IsPrimitiveRoot ζ p →
      ∀ (S : Finset ℕ), S.card ≤ b → ∀ (g h : Polynomial ℂ),
        (∀ i, g.coeff i ∈ powers E ζ S) → (∀ i, h.coeff i ∈ powers E ζ S) →
        0 < g.natDegree → 0 < h.natDegree → g*h ≠ atValue F ζ := by
  obtain ⟨D,hD⟩ := exists_width F
  let d := Module.finrank ℚ E
  have hd : 0 < d := Module.finrank_pos
  let C := 8*d
  have hC : 0 < C := Nat.mul_pos (by decide) hd
  let t := C^b
  refine ⟨max t (2*(d*(4+D*t)+1)),?_⟩
  intro p hP hp ζ hζ S hS g h hg hh hg' hh' he
  have ht : C^S.card ≤ t := Nat.pow_le_pow_right hC hS
  let n := p/C+1
  have hn : p ≤ C*n := by
    have hu := Nat.mod_add_div p C
    have hv := Nat.mod_lt p hC
    unfold n
    rw [mul_add,mul_one]
    omega
  obtain ⟨k,ξ,hk,hk',hξ,heq,hc⟩ := compress hp hζ (show 0 < n from Nat.zero_lt_succ _) hn S
    (ht.trans_lt ((le_max_left _ _).trans_lt hP))
  have hu : d*(4*n+D*k) < p-1 := compression_bound (hk'.trans ht) ((le_max_right _ _).trans_lt hP)
  have hv : 4*n+D*k < (minpoly E ξ).natDegree := by
    by_contra! h
    exact hu.not_ge ((degree_lower (E:=E) hp hξ).trans (Nat.mul_le_mul_left d h))
  exact no_factor hm (hi k hk) hD heq hv hc hg hh hg' hh' he

end
end ZilberPink.CycloSpecialization
