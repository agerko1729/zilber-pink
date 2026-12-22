import ZilberPink.ModularCurves.Ordinary
import ZilberPink.ModularCurves.PlaneHeight

/-!
# Remaining modular curve tests

Every pair projection satisfies an irreducible complex plane
equation. When its two degrees differ the height estimate
applies. It is therefore enough to treat ordinary triples with
three equal-bidegree projections, and ordinary pairs with equal
bidegrees on both matched projections. Equal bidegrees mean
equality of the two degrees of each equation separately.
-/

namespace ZilberPink.Legendre.ModularValuation

open Set Coordinates Factors DisjointCusp TriangleCusp AffineLine ModelObj IncidenceCount
open Polynomial Legendre.AtInfinity Legendre.CuspBalance
open Polynomial.Bivariate (equivMvPolynomial swap swap_swap_apply aevalAeval_swap)
noncomputable section

variable {k : ℕ} {Y : Subvariety (power k).X} {i j : Fin k}

theorem eval_bivar (p : Bivar) (x y : ℂ) :
    PlaneZeros.eval p x y = (aevalAeval x y) p := by
  have h : PlaneZeros.eval p x y = (p.map (evalRingHom x)).eval y := by
    simp [PlaneZeros.eval,PlaneZeros.specialize]
  rw [h,←eval₂_eq_eval_map,eval₂_evalRingHom,←coe_aevalAeval_eq_evalEval]

private theorem eval_mv (p : PrimeChart.Pol 2) (v : Vec 2) :
    PlaneZeros.eval ((equivMvPolynomial ℂ).symm p) (v 0) (v 1) = MvPolynomial.eval v p := by
  rw [eval_bivar]
  have h : (aevalAeval (v 0) (v 1)).comp (equivMvPolynomial ℂ).symm.toAlgHom = MvPolynomial.aeval v := by
    ext i
    fin_cases i <;> simp
  exact DFunLike.congr_fun h p

private theorem irred_relation (hd : sdim Y ≤ 1) (i j : Fin k) :
    ∃ p : Bivar, Irreducible p ∧ ∀ x ∈ (Y : Set (power k).X),
      PlaneZeros.eval p (invariant x i) (invariant x j) = 0 := by
  let f := origin.slot line k ∘ ![i,j]
  have hf (l) : (power k).M.RegularInCharts line.M (f l) := origin.slot_regular line k _
  obtain ⟨p,hp,he⟩ := exists_j_relation hf (Y:=Y) (by omega : sdim Y < 2)
  let Z := fun p : PrimeChart.Pol 2 => {x : (power k).X | MvPolynomial.eval (js f x) p = 0}
  have hZ (p : PrimeChart.Pol 2) : IsClosed (Z p) := by
    have h := (AffinePrincipal.closed_zero (1 : PrimeChart.Pol 2) one_ne_zero p).preimage (regular_js hf).continuous
    simpa only [preimage_setOf_eq,Function.comp_apply,into,AffinePrincipal.back_into] using h
  have h : ∃ q, Irreducible q ∧ (Y : Set (power k).X) ⊆ Z q := by
    change (Y : Set (power k).X) ⊆ Z p at he
    induction p using WfDvdMonoid.induction_on_irreducible with
    | zero => exact (hp rfl).elim
    | unit p hu =>
      obtain ⟨x,hx⟩ := Y.isIrreducible.nonempty
      exact ((hu.map (MvPolynomial.eval (js f x))).ne_zero (he hx)).elim
    | mul p q hne hq ih =>
      have hh : (Y : Set (power k).X) ⊆ Z q ∪ Z p := by
        intro x hx
        have hv : MvPolynomial.eval (js f x) (q*p) = 0 := he hx
        rwa [map_mul,mul_eq_zero] at hv
      rcases isPreirreducible_iff_isClosed_union_isClosed.mp Y.isIrreducible.2 _ _ (hZ q) (hZ p) hh with h|h
      · exact ⟨q,hq,h⟩
      exact ih hne h
  obtain ⟨q,hq,hr⟩ := h
  refine ⟨(equivMvPolynomial ℂ).symm q,hq.map _,fun x hx => ?_⟩
  exact (eval_mv q (js f x)).trans (hr hx)

/-- An equation with equal degrees need not be invariant under
the interchange of the variables. -/
def EqualDegrees (Y : Subvariety (power k).X) (i j : Fin k) :=
  ∃ p : Bivar, Irreducible p ∧ innerDegree p = p.natDegree ∧
    ∀ x ∈ (Y : Set (power k).X), PlaneZeros.eval p (invariant x i) (invariant x j) = 0

theorem test_or_equal_degrees (hd : sdim Y ≤ 1) (i j : Fin k) :
    PairTest Y i j ∨ EqualDegrees Y i j := by
  obtain ⟨p,hp,he⟩ := irred_relation hd i j
  rcases lt_trichotomy (innerDegree p) p.natDegree with h|h|h
  · exact Or.inl (Or.inr (gap_of_relation (Plane.gap p hp (fun i => (degree_le_inner p i).trans_lt h)) he))
  · exact Or.inr ⟨p,hp,h,he⟩
  have h' : innerDegree (swap p) < (swap p).natDegree := by
    rwa [←Schneider.degree_swap,swap_swap_apply,Schneider.degree_swap]
  have hi : Irreducible (swap p) := hp.map _
  apply Or.inl
  apply Or.inr
  apply gap_swap
  apply gap_of_relation (Plane.gap _ hi (fun i => (degree_le_inner _ i).trans_lt h'))
  intro x hx
  rw [eval_bivar,aevalAeval_swap,←eval_bivar,he x hx]

end
end ZilberPink.Legendre.ModularValuation
