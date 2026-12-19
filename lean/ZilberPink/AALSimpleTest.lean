import ZilberPink.AALSimpleLocus
import ZilberPink.AAAProjection

/-!
# An algebraic polynomial outside whose zeros every fiber is good
-/

namespace ZilberPink.PrimeChart.ArithmeticProjection

open Coordinates Set Filter
open scoped Topology

variable {n d : ℕ} (P : Spec n) [Algebra (Pol d) (Coord P)]
    [IsScalarTower ℂ (Pol d) (Coord P)]
    [Algebra.IsIntegral (Pol d) (Coord P)] [FaithfulSMul (Pol d) (Coord P)]
    {S : Set (Vec n)} {E : Fin d → Pol n}

theorem exists_simple_open (hS : Invariant S) (hV : Invariant (locus P)) (hE : ∀ i, Algebraic (E i))
    (he : ∀ t x, x ∈ projectionFiber P t ↔ x ∈ locus P ∧ values E x = t)
    {p : Pol n} (hp : p ∉ P.asIdeal) (hr : ∀ x ∈ locus P, MvPolynomial.eval x p ≠ 0 → x ∈ S) :
    ∃ Q : Pol d, Algebraic Q ∧ Q ≠ 0 ∧ ∀ t, MvPolynomial.eval t Q ≠ 0 → t ∈ Simple S (locus P) E := by
  classical
  obtain ⟨q,hq,hq'⟩ := exists_projection_test (d := d) P hp
  choose r hnr hs using fun i => exists_simple_test (d := d) (coords P i)
  let f := fun i => minpoly (Pol d) (coords P i)
  have hf (x : Vec n) (hx : x ∈ locus P) (i : Fin n) :
      (f i).eval₂ (MvPolynomial.eval (values E x)) (x i) = 0 := by
    obtain ⟨g,hg,hh⟩ := (he (values E x) x).mpr ⟨hx,rfl⟩
    rw [← congrFun hh i]
    exact hg.root _
  let R := q * ∏ i, r i
  have hn : R ≠ 0 := mul_ne_zero hq (Finset.prod_ne_zero_iff.mpr fun i _ => hnr i)
  have hbad (t : Vec d) (ht : t ∈ (Simple S (locus P) E)ᶜ) : MvPolynomial.eval t R = 0 := by
    by_contra h
    simp only [R,map_mul,mul_ne_zero_iff,map_prod,Finset.prod_ne_zero_iff,Finset.mem_univ,forall_const] at h
    apply ht
    intro x hx he'
    have hpr := (hq' t h.1 x ((he t x).mpr ⟨hx,he'⟩)).2.1
    exact ⟨hr x hx hpr,f,hf,fun i => hs i t _ (h.2 i) (he' ▸ hf x hx i)⟩
  obtain ⟨Q,hQ,hne,hgood⟩ := (invariant_simple hS hV hE).complement.nonzero_equation hn hbad
  exact ⟨Q,hQ,hne,fun t ht => not_not.mp (mt (hgood t) ht)⟩

omit [IsScalarTower ℂ (Pol d) (Coord P)] [Algebra.IsIntegral (Pol d) (Coord P)]
  [FaithfulSMul (Pol d) (Coord P)] in
theorem simple_local_form (he : ∀ t x, x ∈ projectionFiber P t ↔ x ∈ locus P ∧ values E x = t)
    {t : Vec d} (ht : t ∈ Simple S (locus P) E) {x : Vec n} (hx : x ∈ projectionFiber P t) :
    ∃ b : Vec d → Vec n, AnalyticAt ℂ b t ∧ ∃ V ∈ 𝓝 x,
      ∀ᶠ u in 𝓝 t, ∀ y ∈ projectionFiber P u ∩ V, y = b u := by
  obtain ⟨hx,hx'⟩ := (he t x).mp hx
  obtain ⟨_,f,hf,hd⟩ := ht x hx hx'
  have hh : ∀ i, (f i).eval₂ (MvPolynomial.eval t) (x i) = 0 := hx' ▸ hf x hx
  obtain ⟨b,hb,_,V,hV,h⟩ := exists_analytic_tuple hh hd
  refine ⟨b,hb,V,hV,?_⟩
  filter_upwards [h] with u hu y hy
  obtain ⟨hy',hyu⟩ := (he u y).mp hy.1
  exact (hu y hy.2).mp (hyu ▸ hf y hy')

end ZilberPink.PrimeChart.ArithmeticProjection
