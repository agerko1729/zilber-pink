import ZilberPink.SpinPermuteSurjective
import ZilberPink.SpinPermuteCriterion
import ZilberPink.SpinSliceDrop
import ZilberPink.AffinePrincipalDimension

/-!
# Arithmeticity in arbitrary codimension via lines carrying the full fundamental group
-/

namespace ZilberPink.Coordinates.AffinePrincipal

open Set Function Filter Module
open scoped Topology
noncomputable section

variable {d n : ℕ} {p : PrimeChart.Pol d}

variable (hp : p ≠ 0) (ha : PrimeChart.ArithmeticProjection.Algebraic p)
  {r : ℕ} (V : Variation (obj p hp).M r)
  {Y : Subvariety (obj p hp).X}

include ha

theorem exists_surjective_special_line (hY : Y ∈ V.data.special) (hd : sdim Y + 1 = d)
    {D : Set (obj p hp).X} (hD : IsClosed D) (hn : ¬ (Y : Set (obj p hp).X) ⊆ D) :
    ∃ (P : Finset ℂ) (f : AffineLine.Space P → (obj p hp).X)
      (hf : (AffineLine.model P).RegularInCharts (obj p hp).M f) (u : AffineLine.Space P),
      (∀ t ∈ P, IsAlgebraic ℚ t) ∧
      (∀ t, IsAlgebraic ℚ (AffineLine.coord t) → (obj p hp).M.AlgebraicPoint (f t)) ∧
      (∀ t, Surjective (FundamentalGroup.map hf.onPoints t)) ∧
      point u ∈ (V.pullback hf).data.special ∧ f u ∈ (Y : Set (obj p hp).X) \ D := by
  have hy : Y ≠ whole (obj p hp).X := by
    intro he
    rw [he,dimension] at hd
    omega
  obtain ⟨S,hS,hs,h⟩ := V.exists_closed_of_special_drop (B:=obj p hp) hY hy
  obtain ⟨P,f,hf,b,u,hP,ht,hw,hb,hu⟩ := exists_surjective_line hp ha hd hD hn hS hs
  exact ⟨P,f,hf,u,hP,ht,hw,h P f hf b u hu.1 hb,hu⟩

variable (h : ∀ (P : Finset ℂ) (f : AffineLine.Space P → (obj p hp).X)
      (hf : (AffineLine.model P).RegularInCharts (obj p hp).M f),
      (∀ t ∈ P, IsAlgebraic ℚ t) →
      (∀ t, Surjective (FundamentalGroup.map hf.onPoints t)) →
      ∀ u, point u ∈ (V.pullback hf).data.special → IsAlgebraic ℚ (AffineLine.coord u))

include h

theorem arithmetic_special_divisor_of_loops (hY : Y ∈ V.data.special) (hd : sdim Y + 1 = d) :
    Chow.DefinedOverAlgebraics (obj p hp).M.chow (Y : Set (obj p hp).X) := by
  let B := obj p hp
  let S := {x ∈ (Y : Set B.X) | B.M.AlgebraicPoint x}
  have he : closure S = (Y : Set B.X) := by
    refine Subset.antisymm (closure_minimal (fun _ hx => hx.1) Y.isClosed) ?_
    by_contra hn
    obtain ⟨P,f,hf,u,hP,ht,hw,hu,hy,hz⟩ := exists_surjective_special_line hp ha V hY hd isClosed_closure hn
    exact hz (subset_closure ⟨hy,ht u (h P f hf hP hw u hu)⟩)
  rw [←he]
  exact (stable p ha hp).closure_defined_of_algebraicPoint (fun _ hx => hx.2)

theorem arithmetic_specials_of_loops
    (hd : ∀ x, ScalarIncidence.DetectsAt (B:=obj p hp) V x) : V.ArithmeticSpecials (B:=obj p hp) :=
  ScalarIncidence.arithmetic_specials hp V (fun _ => arithmetic_special_divisor_of_loops hp ha V h) ha hd

end
end ZilberPink.Coordinates.AffinePrincipal
