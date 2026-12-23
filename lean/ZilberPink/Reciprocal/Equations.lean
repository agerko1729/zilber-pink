import ZilberPink.HeckeRatio.AtInfinity
import ZilberPink.HeckeRatio.Absorption

/-!
# Reciprocal plane equations and specialization of their coefficients
-/

/-!
## The pure terms of highest degree on the transformed plane
-/

namespace ZilberPink.Legendre.CM.Node.HeckeTarget
open MvPolynomial
noncomputable section

/-- Both pure terms occur in the top homogeneous part. It may
vanish along the diagonal and have repeated linear factors. -/
structure PureTerms (F : MvPolynomial (Fin 2) Coeff) (d : ℕ) : Prop where
  positive : 0 < d
  degree_le : F.totalDegree ≤ d
  first : F.coeff (Finsupp.single 0 d) ≠ 0
  second : F.coeff (Finsupp.single 1 d) ≠ 0

theorem PureTerms.map {F : MvPolynomial (Fin 2) Coeff} {d : ℕ}
    (h : PureTerms F d) (σ : ℂ ≃+* ℂ) : PureTerms (map (restrictAut σ) F) d := by
  have he := support_map_of_injective F (restrictAut σ).injective
  refine ⟨h.positive, (totalDegree_le_of_support_subset he.subset).trans h.degree_le, ?_, ?_⟩
  · rw [← mem_support_iff, he, mem_support_iff]
    exact h.first
  rw [← mem_support_iff, he, mem_support_iff]
  exact h.second

end
end ZilberPink.Legendre.CM.Node.HeckeTarget

/-!
## Specializing a reciprocal plane equation

Specialize the shift and all nonzero coefficients in one tuple.
For each algebraic pair the cleared equation is a polynomial
relation over the algebraic numbers. At the new pole it reduces
to the coefficient of the second pure power, which stays nonzero.
-/

namespace ZilberPink.Legendre.CM.Node.HeckeTarget

open MvPolynomial Filter
open scoped Topology
open private Mon form coeff_form from ZilberPink.HeckeRatio.Absorption
noncomputable section

private def cleared (S : Finset Mon) (d : ℕ) (c : Mon → ℂ) (x z : ℂ) :=
  ∑ i ∈ S, c i * x^(i 0) * z^(d - i 1)

private theorem cleared_eval {S : Finset Mon} {d : ℕ} (h : ∀ i ∈ S, i 0 + i 1 ≤ d)
    (c : Mon → ℂ) (x : ℂ) {z : ℂ} (hz : z ≠ 0) :
    cleared S d c x z = eval ![x, z⁻¹] (form S c) * z^d := by
  rw [cleared, form, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [eval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_zero,
    pow_sub₀ _ hz (by have := h i hi; omega), inv_pow]
  ring

private theorem cleared_pole {S : Finset Mon} {d : ℕ} (h : ∀ i ∈ S, i 0 + i 1 ≤ d)
    (ht : Finsupp.single 1 d ∈ S) (c : Mon → ℂ) (x : ℂ) :
    cleared S d c x 0 = c (Finsupp.single 1 d) := by
  rw [cleared, Finset.sum_eq_single (Finsupp.single 1 d)]
  · simp
  · intro i hi hn
    have hu := h i hi
    have hl : i 1 < d := by
      by_contra! he
      apply hn
      ext k
      fin_cases k <;> simp <;> omega
    rw [zero_pow (Nat.sub_pos_of_lt hl).ne', mul_zero]
  exact fun h' => (h' ht).elim

private theorem specializes_cleared {n : ℕ} {u v : Fin (n+1) → ℂ}
    (hs : Specialization.Specializes u v) (S : Finset Mon) (d : ℕ) (j : Mon → Fin (n+1))
    {x y : ℂ} (hx : IsAlgebraic ℚ x) (hy : IsAlgebraic ℚ y)
    (he : cleared S d (u ∘ j) x (y - u 0) = 0) :
    cleared S d (v ∘ j) x (y - v 0) = 0 := by
  let a : Coeff := ⟨x, mem_algebraicClosure_iff.mpr hx⟩
  let b : Coeff := ⟨y, mem_algebraicClosure_iff.mpr hy⟩
  let P : MvPolynomial (Fin (n+1)) Coeff :=
    ∑ i ∈ S, X (j i) * C a ^ (i 0) * (C b - X 0) ^ (d - i 1)
  have h (w : Fin (n+1) → ℂ) : Specialization.value w P = cleared S d (w ∘ j) x (y - w 0) := by
    simp only [Specialization.value, P, map_sum, map_mul, map_sub, map_pow, eval₂Hom_X', eval₂Hom_C]
    rfl
  exact (h v).symm.trans (hs P ((h u).trans he))

/-- One algebraic equation and shift work for all algebraic pairs
of the complex equation, including when the shift is transcendental. -/
theorem reciprocal_specialize (F : MvPolynomial (Fin 2) ℂ) (a : ℂ) {d : ℕ}
    (hd : 0 < d) (ht : F.totalDegree ≤ d)
    (hx : F.coeff (Finsupp.single 0 d) ≠ 0) (hy : F.coeff (Finsupp.single 1 d) ≠ 0) :
    ∃ (G : MvPolynomial (Fin 2) Coeff) (t : ℂ), PureTerms G d ∧ IsAlgebraic ℚ t ∧
      ∀ x y : ℂ, IsAlgebraic ℚ x → IsAlgebraic ℚ y → y ≠ a → eval ![x, (y-a)⁻¹] F = 0 →
        y ≠ t ∧ aeval ![x, (y-t)⁻¹] G = 0 := by
  classical
  let S := F.support
  let e := Fintype.equivFin S
  let j := fun i : Mon => if h : i ∈ S then (e ⟨i, h⟩).succ else 0
  let u : Fin (Fintype.card S + 1) → ℂ := Fin.cons a (fun k => F.coeff (e.symm k).val)
  have hc (i : Mon) (hi : i ∈ S) : u (j i) = F.coeff i := by
    simp only [u, j, dif_pos hi, Fin.cons_succ, Equiv.symm_apply_apply]
  have he : form S (u ∘ j) = F := by
    apply MvPolynomial.ext
    intro i
    rw [coeff_form]
    split
    · exact hc i ‹_›
    exact (notMem_support_iff.mp ‹_›).symm
  have hn : ∀ᶠ w in 𝓝 u, ∀ i : S, w (j i) ≠ 0 :=
    eventually_all.mpr fun i => (continuous_apply (j i)).continuousAt.eventually_ne
      ((hc i i.property).trans_ne (mem_support_iff.mp i.property))
  obtain ⟨v, hv, ha, hs⟩ := mem_closure_iff_nhds.mp (Specialization.algebraic_dense u) _ hn
  let b := fun i : Mon => (⟨v (j i), mem_algebraicClosure_iff.mpr (ha _)⟩ : Coeff)
  let G := form S b
  have hg : G.support = F.support := by
    ext i
    change i ∈ (form S b).support ↔ i ∈ S
    rw [mem_support_iff, coeff_form]
    by_cases hi : i ∈ S
    · have hh : b i ≠ 0 := fun h => hv ⟨i, hi⟩ (congrArg (fun z : Coeff => (z:ℂ)) h)
      simp [hi, hh]
    simp [hi]
  have hp : PureTerms G d := by
    refine ⟨hd, ?_, ?_, ?_⟩
    · unfold totalDegree
      rw [hg]
      exact ht
    · rwa [← mem_support_iff, hg, mem_support_iff]
    rwa [← mem_support_iff, hg, mem_support_iff]
  have hh (i : Mon) (hi : i ∈ S) : i 0 + i 1 ≤ d := by
    have h := (le_totalDegree hi).trans ht
    rwa [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at h
  refine ⟨G, v 0, hp, ha 0, fun x y hu hw hya hf => ?_⟩
  have h := specializes_cleared hs S d j hu hw (by
    rw [show u 0 = a from rfl, cleared_eval hh _ _ (sub_ne_zero.mpr hya), he, hf, zero_mul])
  have hyt : y ≠ v 0 := by
    intro h'
    have hi : Finsupp.single 1 d ∈ S := mem_support_iff.mpr hy
    rw [h', sub_self, cleared_pole hh hi] at h
    exact hv ⟨_, hi⟩ h
  have hz := sub_ne_zero.mpr hyt
  rw [cleared_eval hh _ _ hz] at h
  have hb (z : Fin 2 → ℂ) : aeval z G = eval z (form S (v ∘ j)) := by
    simp only [G, form, map_sum, aeval_monomial, eval_monomial]
    rfl
  exact ⟨hyt, (hb _).trans ((mul_eq_zero.mp h).resolve_right (pow_ne_zero _ hz))⟩

end
end ZilberPink.Legendre.CM.Node.HeckeTarget
