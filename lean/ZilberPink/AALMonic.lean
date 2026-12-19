import ZilberPink.AALGraph
import ZilberPink.AALCoefficient

/-!
# Monic equations over the algebraic numbers

Apply a linear retraction onto the algebraic numbers to the
coefficients. Evaluation commutes with this operation at
algebraic points. Density then proves the relation everywhere.
-/

namespace ZilberPink.Coordinates.ProjectiveModel.CurveProjection.Arithmetic

open PrimeChart.ArithmeticProjection Filter Set
open scoped Topology

private theorem exists_retraction : ∃ f : ℂ →+ ℂ, f 1 = 1 ∧ (∀ z, IsAlgebraic ℚ (f z)) ∧
    ∀ t, IsAlgebraic ℚ t → ∀ a, f (a*t) = f a*t := by
  let K := algebraicClosure ℚ ℂ
  let v := Algebra.linearMap K ℂ
  obtain ⟨g,hg⟩ := v.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr (algebraMap K ℂ).injective)
  let h := v.comp g
  have h₁ : h 1 = 1 := by
    have he : g (algebraMap K ℂ 1) = 1 := LinearMap.congr_fun hg 1
    change algebraMap K ℂ (g 1) = 1
    rw [map_one] at he
    rw [he,map_one]
  refine ⟨h.toAddMonoidHom,h₁,fun z => mem_algebraicClosure_iff.mp (g z).property,fun t ht a => ?_⟩
  let u : K := ⟨t,mem_algebraicClosure_iff.mpr ht⟩
  have he := h.map_smul u a
  change h (t*a) = t*h a at he
  change h (a*t) = h a*t
  rw [mul_comm a t,he,mul_comm]

variable {T : Type} [TopologicalSpace T] {n : ℕ} {N : ProjectiveModel T n}
    {P : Finset ℂ} {G : N.CurveProjection P} (h : G.Arithmetic)

private theorem continuous_bivariate (p : PrimeChart.Pol n) (q : Polynomial (Polynomial ℂ)) (i : Fin n) :
    Continuous (fun v : Vec n => q.eval₂ (Polynomial.evalRingHom (MvPolynomial.eval v p)) (v i)) := by
  induction q using Polynomial.induction_on' with
  | add f g hf hg => simp only [Polynomial.eval₂_add]; exact hf.add hg
  | monomial k c =>
    simp only [Polynomial.eval₂_monomial]
    exact (c.continuous.comp p.continuous_eval).mul ((continuous_apply i).pow k)

include h in
theorem monic (i : Fin n) :
    ∃ q : Polynomial (Polynomial ℂ), q.Monic ∧ (∀ a b, IsAlgebraic ℚ ((q.coeff a).coeff b)) ∧
      ∀ x, q.eval₂ (Polynomial.evalRingHom (AffineLine.coord (G.f x))) (N.chart G.j x i) = 0 := by
  obtain ⟨f,hf,ha,hm⟩ := exists_retraction
  obtain ⟨p,hp,he⟩ := G.monic i
  let q := move (move f) p
  refine ⟨q,monic_move _ (move_one f hf) hp,fun a b => ha _,?_⟩
  have hv (x : T) (hx : N.AlgebraicPoint x) :
      q.eval₂ (Polynomial.evalRingHom (AffineLine.coord (G.f x))) (N.chart G.j x i) = 0 := by
    let t := AffineLine.coord (G.f x)
    have ht := (h.algebraicPoint_iff x).mp hx
    have hu := h.stable.chart_algebraic hx (G.coord_ne x) i
    have heq (a : Polynomial ℂ) : (Polynomial.evalRingHom t) (move f a) = f ((Polynomial.evalRingHom t) a) :=
      eval₂_move f f (RingHom.id ℂ) (fun _ => rfl) t (hm t ht) a
    exact (eval₂_move (move f) f (Polynomial.evalRingHom t) heq _ (hm _ hu) p).trans
      ((congrArg f (he x)).trans (map_zero f))
  intro x
  obtain ⟨s,hs,ht⟩ := h.stable.exists_algebraicPoint_seq N.definedOverAlgebraics_univ (mem_univ x) (G.coord_ne x)
  rw [← G.parameter]
  apply (isClosed_eq (continuous_bivariate G.param q i) continuous_const).mem_of_tendsto ht
  exact Eventually.of_forall fun j => by
    change q.eval₂ (Polynomial.evalRingHom (MvPolynomial.eval (N.chart G.j (s j)) G.param)) (N.chart G.j (s j) i) = 0
    rw [G.parameter]
    exact hv _ (hs j).2.2

end ZilberPink.Coordinates.ProjectiveModel.CurveProjection.Arithmetic
