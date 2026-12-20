import ZilberPink.SpinSliceLine
import ZilberPink.SpinSliceDrop
import ZilberPink.SpinSliceMotion
import ZilberPink.AffinePrincipalDimension

/-!
# Arithmeticity of special divisors by testing punctured lines

An auxiliary finite family of variations may be required to have
positive period dimension on each test line. The argument does not
require the variations to carry any arithmetic marking.
-/

namespace ZilberPink.Coordinates.AffinePrincipal

open Set Function Filter Module
open scoped Topology
noncomputable section

variable {d n : ℕ} {p : PrimeChart.Pol d}

variable (hp : p ≠ 0) (ha : PrimeChart.ArithmeticProjection.Algebraic p)
  {r : ℕ} (V : Variation (obj p hp).M r)
  {ι : Type} [Finite ι] {k : ι → ℕ} (W : ∀ i, Variation (obj p hp).M (k i))
  (hm : ∀ i, 0 < (W i).data.p (whole (obj p hp).X))
  {Y : Subvariety (obj p hp).X}

include ha hm

theorem exists_special_line (hY : Y ∈ V.data.special) (hd : sdim Y + 1 = d)
    {D : Set (obj p hp).X} (hD : IsClosed D) (hn : ¬ (Y : Set (obj p hp).X) ⊆ D) :
    ∃ (P : Finset ℂ) (f : AffineLine.Space P → (obj p hp).X)
      (hf : (AffineLine.model P).RegularInCharts (obj p hp).M f) (u : AffineLine.Space P),
      (∀ t ∈ P, IsAlgebraic ℚ t) ∧
      (∀ t, IsAlgebraic ℚ (AffineLine.coord t) → (obj p hp).M.AlgebraicPoint (f t)) ∧
      (∀ i, 0 < ((W i).pullback hf).data.p (whole (AffineLine.Space P))) ∧
      point u ∈ (V.pullback hf).data.special ∧ f u ∈ (Y : Set (obj p hp).X) \ D := by
  have hy : Y ≠ whole (obj p hp).X := by
    intro he
    rw [he,dimension] at hd
    omega
  obtain ⟨S,hS,hs,h⟩ := V.exists_closed_of_special_drop (B:=obj p hp) hY hy
  obtain ⟨E,hE,he,h'⟩ := Variation.exists_period_obstacles (B:=obj p hp) W hm hS hs
  obtain ⟨P,f,hf,a,b,u,hP,ht,hb,hu⟩ := exists_algebraic_line hp ha hd hD hn hE he
  obtain ⟨hb,hw⟩ := h' P f hf a b hb
  exact ⟨P,f,hf,u,hP,ht,hw,h P f hf b u hu.1 hb,hu⟩

theorem arithmetic_special_divisor
    (h : ∀ (P : Finset ℂ) (f : AffineLine.Space P → (obj p hp).X)
      (hf : (AffineLine.model P).RegularInCharts (obj p hp).M f),
      (∀ t ∈ P, IsAlgebraic ℚ t) →
      (∀ i, 0 < ((W i).pullback hf).data.p (whole (AffineLine.Space P))) →
      ∀ u, point u ∈ (V.pullback hf).data.special → IsAlgebraic ℚ (AffineLine.coord u))
    (hY : Y ∈ V.data.special) (hd : sdim Y + 1 = d) :
    Chow.DefinedOverAlgebraics (obj p hp).M.chow (Y : Set (obj p hp).X) := by
  let B := obj p hp
  let S := {x ∈ (Y : Set B.X) | B.M.AlgebraicPoint x}
  have he : closure S = (Y : Set B.X) := by
    refine Subset.antisymm (closure_minimal (fun _ hx => hx.1) Y.isClosed) ?_
    by_contra hn
    obtain ⟨P,f,hf,u,hP,ht,hw,hu,hy,hz⟩ := exists_special_line hp ha V W hm hY hd isClosed_closure hn
    exact hz (subset_closure ⟨hy,ht u (h P f hf hP hw u hu)⟩)
  rw [←he]
  exact (stable p ha hp).closure_defined_of_algebraicPoint (fun _ hx => hx.2)

end
end ZilberPink.Coordinates.AffinePrincipal
