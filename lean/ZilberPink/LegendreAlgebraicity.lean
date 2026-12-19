import ZilberPink.LegendreAutDiagonal
import ZilberPink.PeriodSquareRigid
import ZilberPink.OCBasis

/-!
# Algebraicity and Galois invariance of quadratic Legendre parameters
-/

namespace ZilberPink.Legendre

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates PeriodSquare MvPolynomial

/-- Among germs related by a complex fractional linear transformation
of periods, algebraic dependence of the two parameters is equivalent
to the existence of a rational fractional linear transformation. -/
theorem PeriodSquare.Graph.rational_iff (G : Graph) (h : Corresponds G.x G.y) :
    G.Rational ↔ ∃ q : Poly, q ≠ 0 ∧ G.Vanishes q := by
  refine ⟨G.exists_polynomial,?_⟩
  rintro ⟨q,hq,he⟩
  exact G.rational_from_simple h hq he (fun R _ hr _ hp hn => R.rational_of_simple hr hp hn)

theorem PeriodSquare.Graph.conjugate_rational (G : Graph) (hr : G.Rational) (σ : ℂ ≃+* ℂ) :
    ∃ H : Graph, H.x = σ G.x ∧ H.y 0 = σ (G.y 0) ∧ H.Rational ∧
      (∀ n, iteratedDeriv n H.y 0 = σ (iteratedDeriv n G.y 0)) ∧
      ∀ p, G.Vanishes p ↔ H.Vanishes (p.map σ.toRingHom) :=
  Graph.exists_conjugate_rational (fun R h _ hp hn => R.rational_of_simple h hp hn) G hr σ

/-- Only the parameters are conjugated. -/
theorem exceptional_stable {x : ℂ} (hx : x ∈ exceptional) (σ : ℂ ≃+* ℂ) : σ x ∈ exceptional :=
  PeriodSquare.exceptional_conjugate (fun R h _ hp hn => R.rational_of_simple h hp hn) hx σ

theorem exceptional_invariant (σ : ℂ ≃+* ℂ) (x : ℂ) : σ x ∈ exceptional ↔ x ∈ exceptional :=
  ⟨fun h => σ.symm_apply_apply x ▸ exceptional_stable h σ.symm,fun h => exceptional_stable h σ⟩

theorem exceptional_algebraic {x : ℂ} (hx : x ∈ exceptional) : IsAlgebraic ℚ x := by
  apply algebraic_of_countable_orbit
  apply countable_exceptional.mono
  rintro _ ⟨σ,rfl⟩
  exact exceptional_stable hx σ.toRingEquiv

theorem algebraic_of_quadratic {x : ℂ} (hx : x ∈ cut) (h : UpperCharts.QuadraticSlope (tau x)) :
    IsAlgebraic ℚ x := by
  have he : x ≠ 1 := fun e => Complex.slitPlane_ne_zero hx.1 (sub_eq_zero.mpr e.symm)
  have hn : x ≠ 0 := by
    intro h
    have hh := Complex.slitPlane_ne_zero hx.2
    apply hh
    simp [h]
  have ht : x ∉ twice := by simp [twice,hn,he]
  let z := AffineLine.of x ht
  let w := AffineLine.of (1/2:ℂ) (show (1/2:ℂ) ∉ twice by norm_num [twice])
  have hu : usual.f z = x := sub_zero _
  have hv : usual.sheet w = .middle := by change Patch.pick (1/2-0) = _; norm_num [Patch.pick]
  have hi : z ∈ usual.charts.patch w := by
    change usual.f z ∈ (usual.sheet w).region
    rwa [hu,hv]
  have hp : usual.variation.pointOrbitRank z = 0 := by
    apply (usual.charts.pointOrbitRank_zero_iff hi).mpr
    change UpperCharts.QuadraticSlope ((usual.sheet w).value (usual.f z))
    rwa [hu,hv]
  exact exceptional_algebraic (hu ▸ (usual.rank_zero z).mp hp)
end
end ZilberPink.Legendre
