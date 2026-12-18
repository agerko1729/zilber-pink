import ZilberPink.ChartPrime
import ZilberPink.PrimeChartHeight

/-!
# Dimension bounds from a standard affine chart

Every chain ending in a subvariety meets a common standard
chart. Among the finitely many charts meeting the subvariety,
choose one with maximum coheight of its prime. This coheight
then bounds the lengths of all such chains. Since one of the
coordinates is identically one, the coheight is strictly less
than the number of homogeneous coordinates.
-/

namespace ZilberPink.Coordinates.ProjectiveModel

variable {X : Type} [TopologicalSpace X] {n : ℕ} (M : ProjectiveModel X n)

private theorem exists_chart_index (Z : Subvariety X) :
    ∃ j, ∃ x ∈ (Z : Set X), M.rep x j ≠ 0 := by
  obtain ⟨x, hx⟩ := Z.isIrreducible.nonempty
  obtain ⟨j, hj⟩ : ∃ j, M.rep x j ≠ 0 := by
    by_contra! h
    exact M.nonzero x (funext h)
  exact ⟨j, x, hx, hj⟩

/-- Choose the chart using a point of the smallest subvariety.
The chain of affine primes has the same length in the dual order. -/
theorem exists_chartPrime_chain (s : LTSeries (Subvariety X)) :
    ∃ (j : Fin n) (hj : ∃ x ∈ (s.last : Set X), M.rep x j ≠ 0),
      s.length ≤ Order.coheight (M.chartPrime j s.last hj) := by
  obtain ⟨j, x, hx, hj⟩ := M.exists_chart_index s.head
  have h (i : Fin (s.length + 1)) : ∃ y ∈ (s i : Set X), M.rep y j ≠ 0 :=
    ⟨x, s.head_le i hx, hj⟩
  let f := fun i => OrderDual.toDual (M.chartPrime j (s i) (h i))
  have hf : StrictMono f := fun i k hik => (M.chartPrime_lt_iff (h i) (h k)).mpr (s.strictMono hik)
  let t := LTSeries.mk s.length f hf
  exact ⟨j, h (Fin.last _), Order.length_le_height_last (p := t)⟩

/-- A single chart bounds the height of the subvariety. This does
not require the ambient space to have finite dimension. -/
theorem exists_chartPrime_height (Z : Subvariety X) :
    ∃ (j : Fin n) (hj : ∃ x ∈ (Z : Set X), M.rep x j ≠ 0),
      Order.height Z ≤ Order.coheight (M.chartPrime j Z hj) := by
  classical
  let J := {j : Fin n // ∃ x ∈ (Z : Set X), M.rep x j ≠ 0}
  let c := fun j : J => Order.coheight (M.chartPrime j.val Z j.property)
  obtain ⟨j, hj⟩ := M.exists_chart_index Z
  have ne : (Finset.univ : Finset J).Nonempty := ⟨⟨j, hj⟩, Finset.mem_univ _⟩
  obtain ⟨k, _, hk⟩ := Finset.exists_max_image Finset.univ c ne
  refine ⟨k.val, k.property, Order.height_le ?_⟩
  intro s hs
  have h := M.exists_chartPrime_chain s
  rw [hs] at h
  obtain ⟨i, hi, hb⟩ := h
  exact hb.trans (hk ⟨i, hi⟩ (Finset.mem_univ _))

/-- Normalization gives one nonzero equation on the affine chart. -/
theorem coheight_chartPrime_lt (j : Fin n) (Z : Subvariety X)
    (hj : ∃ x ∈ (Z : Set X), M.rep x j ≠ 0) :
    Order.coheight (M.chartPrime j Z hj) < (n : ℕ∞) := by
  let P : PrimeChart.Spec n := ⟨⊥, inferInstance⟩
  have hh : P < M.chartPrime j Z hj := by
    refine lt_iff_le_not_ge.mpr ⟨show (⊥ : Ideal _) ≤ _ from bot_le, fun h => ?_⟩
    let f : MvPolynomial (Fin n) ℂ := MvPolynomial.X j - 1
    have hm : f ∈ (M.chartPrime j Z hj).asIdeal := (M.mem_chartPrime j Z hj f).mpr
      fun x _ hx => by simp [f, chart, hx]
    have he : f = 0 := h hm
    have hz := congrArg (MvPolynomial.eval (0 : Vec n)) he
    simp [f] at hz
  have hc : Order.coheight P ≤ (n : ℕ∞) :=
    (le_add_of_nonneg_left bot_le).trans (PrimeChart.height_add_coheight_le P)
  exact (ENat.add_one_le_iff' (ENat.coe_ne_top n)).mp ((Order.coheight_add_one_le hh).trans hc)

include M in
/-- The height is bounded by the dimension of the ambient projective space. -/
theorem height_lt_ambient (Z : Subvariety X) : Order.height Z < (n : ℕ∞) := by
  obtain ⟨j, hj, h⟩ := M.exists_chartPrime_height Z
  exact h.trans_lt (M.coheight_chartPrime_lt j Z hj)

include M in
theorem height_lt_top (Z : Subvariety X) : Order.height Z < ⊤ :=
  (M.height_lt_ambient Z).trans (ENat.coe_lt_top n)

end ZilberPink.Coordinates.ProjectiveModel
