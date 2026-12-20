import ZilberPink.ModularDescentScalar
import ZilberPink.ComparisonImagesPowers
import ZilberPink.QuadraticSlicePoles
import ZilberPink.AffinePrincipalArithmetic
import ZilberPink.AALGraph

/-!
# Arithmetic values for elliptic period maps in arbitrary dimension

A prescribed algebraic point is joined to one with a different
modular invariant. The period on that punctured rational line
is nonconstant, so the arithmetic ramification estimate applies.
-/

namespace ZilberPink.Coordinates.EllipticField

open Set AffinePrincipal Legendre ModularDescent PlaneVariation
noncomputable section
variable {B : ModelObj} {P : Finset ℂ}

def AlgebraicJoin (x y : B.X) : Prop :=
  ∃ (P : Finset ℂ) (u v : AffineLine.Space P) (f : AffineLine.Space P → B.X),
    (∀ t ∈ P, IsAlgebraic ℚ t) ∧ IsAlgebraic ℚ (AffineLine.coord u) ∧
    (AffineLine.model P).RegularInCharts B.M f ∧ f u = x ∧ f v = y

def AlgebraicLines (A : ModelObj) : Prop :=
  ∀ x y, A.M.AlgebraicPoint x → A.M.AlgebraicPoint y → Relation.ReflTransGen (AlgebraicJoin (B:=A)) x y

theorem line_value (U : UpperCharts (AffineLine.model P))
    (hp : ∀ t ∈ P, IsAlgebraic ℚ t) (hn : ¬ ∃ c, ∀ x, U.jValue x = c)
    (x : AffineLine.Space P) (hx : IsAlgebraic ℚ (AffineLine.coord x)) : IsAlgebraic ℚ (U.jValue x) := by
  obtain ⟨n,q,hq,he⟩ := arithmetic_j U hp hn
  apply algebraic_of_finite_orbit
  refine (finite_singleton (U.jValue x)).subset ?_
  rintro _ ⟨σ,rfl⟩
  have h : q.map σ.toRingHom = q := by
    ext k
    rw [Polynomial.coeff_map]
    exact σ.fix (hq k)
  have hh := Polynomial.eval_map_apply (p:=q) σ.toRingHom (AffineLine.coord x)
  rw [h] at hh
  have hy := he _ (AffineLine.coord_notMem x)
  rw [modularFunction,Function.comp_apply,line_coord] at hy
  change σ (U.jValue x) = U.jValue x
  have hu : σ (q.eval (AffineLine.coord x)) = q.eval (σ (AffineLine.coord x)) := hh.symm
  rw [hy,map_div₀,map_pow,hu,Fuchsian.arithmetic_poles hp,σ.fix hx]

theorem algebraic_value (hb : B.M.StableOverAlgebraics) (hB : AlgebraicLines B)
    (U : UpperCharts B.M) (hn : ¬ ∃ c, ∀ x, U.jValue x = c) (x : B.X) (hx : B.M.AlgebraicPoint x) :
    IsAlgebraic ℚ (U.jValue x) := by
  by_contra ha
  have hi (y : B.X) (h : Relation.ReflTransGen (AlgebraicJoin (B:=B)) x y) : U.jValue y = U.jValue x := by
    induction h with
    | refl => rfl
    | @tail y z _ h ih =>
      obtain ⟨P,u,v,f,hP,hu,hf,hy,hz⟩ := h
      let V := U.pullback hf
      have he : V.jValue u = U.jValue x := (congrArg U.jValue hy).trans ih
      have hh : ∃ c, ∀ t, V.jValue t = c := by
        by_contra hk
        exact ha (he ▸ line_value V hP hk u hu)
      obtain ⟨c,hc⟩ := hh
      exact (congrArg U.jValue hz.symm).trans ((hc v).trans ((hc u).symm.trans he))
  have hd := hb.closure_algebraicPoints B.M.definedOverAlgebraics_univ
  have hc : closure {y ∈ (univ : Set B.X) | B.M.AlgebraicPoint y} ⊆ U.jValue ⁻¹' {U.jValue x} :=
    closure_minimal (fun y hy => hi y (hB x y hx hy.2)) (U.isClosed_jValue_fiber B.smooth _)
  rw [hd] at hc
  exact hn ⟨U.jValue x,fun y => hc (mem_univ y)⟩

open ZilberPink.PathCover.QuadraticSlice

theorem principal_lines {d : ℕ} (p : PrimeChart.Pol d) (hp : p ≠ 0) (ha : PrimeChart.ArithmeticProjection.Algebraic p) :
    AlgebraicLines (obj p hp) := by
  intro x y hx hy
  have h (t : (obj p hp).X) (ht : (obj p hp).M.AlgebraicPoint t) (i : Fin d) :
      IsAlgebraic ℚ ((back p t).val i) :=
    (stable p ha hp).chart_algebraic ht (nonzero p t) i.succ
  let u := back p x
  let v := back p y
  let a : Vec d := 0
  let b := endTerm u a v
  have hb (i : Fin d) : IsAlgebraic ℚ (b i) := by
    simpa only [b,endTerm,a,add_zero,Pi.sub_apply] using (h y hy i).sub (h x hx i)
  apply Relation.ReflTransGen.single
  refine ⟨poles u a b,AffineLine.of 0 (zero_valid u a b),AffineLine.of 1 (one_valid u a v),mapPlane u a b,
    algebraic_poles u a b ℚ ha (h x hx) (fun _ => isAlgebraic_zero) hb,isAlgebraic_zero,regular u a b,?_,?_⟩
  · exact (mapPlane_zero u a b).trans (into_back p x)
  exact (mapPlane_one u a v).trans (into_back p y)

end
end ZilberPink.Coordinates.EllipticField
