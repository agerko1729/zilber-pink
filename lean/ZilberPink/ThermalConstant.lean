import ZilberPink.ThermalBox
import ZilberPink.ThermalPadding
import ZilberPink.ThermalMeasured
import ZilberPink.ThermalMean

namespace ZilberPink.Thermal

open Set Function Filter
open scoped Topology
noncomputable section

open MeasureTheory

namespace Box
variable {I J X Y : Type*} [Fintype I] [Fintype J] [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

/-- The input and restored-output costs use the actual product dimension
of each side. The estimates are made before dividing by tensor power. -/
theorem of_prices {g τ A W : ℝ} {l : I → ℕ} {r : J → ℕ} {d : ℕ}
    (hd : 0 < d) (hl : ∏ i, l i = d) (hr : ∏ i, r i = d)
    (B : ∀ n, Measurements μ ν g τ (Fintype.card (Edge (balanced l r n) n)))
    (hA : ∀ n, (∫ x, (B n).arch 0 x ∂μ) + (∫ x, (B n).dyadic 0 x ∂ν) + (B n).normBudget 0 ≤
      copies (balanced l r n) n * A)
    (hW : ∀ n, copies (balanced l r n) n * W ≤ (B n).recovery (Fintype.card (Edge (balanced l r n) n)) +
      2*missed (balanced l r n) n*g*Real.log 2) :
    Nonempty (Boxes g τ (Real.log d) A W) := by
  have h₁ (i : I) : 0 < l i := Nat.pos_of_ne_zero (fun h => hd.ne' (hl.symm.trans (Finset.prod_eq_zero (Finset.mem_univ i) h)))
  have h₂ (j : J) : 0 < r j := Nat.pos_of_ne_zero (fun h => hd.ne' (hr.symm.trans (Finset.prod_eq_zero (Finset.mem_univ j) h)))
  have ht := limit_balanced h₁ h₂ (hl.trans hr.symm)
  rw [← Nat.cast_prod,hl] at ht
  exact measured _ ht (fun n => (B n).chain) hA hW

end Box

namespace Matrices.Prices
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}
    {q d l : ℕ} {T : Mat q d l} (P : Prices μ T)

/-- Quantities for the box argument. Stationarity and additivity enter
in the initial bound. The other bound is transport on the unused ports. -/
structure BoxPrices (ν : Measure Y) (h g : ℝ) (i : Slice T) where
  a : ℕ
  b : ℕ
  left : Fin a → ℕ
  right : Fin b → ℕ
  left_dim : ∏ j, left j = d^i.p
  right_dim : ∏ j, right j = d^i.p
  prices : ∀ n, Measurements μ ν g P.tau (Fintype.card (Box.Edge (Box.balanced left right n) n))
  initial : ∀ n, (∫ x, (prices n).arch 0 x ∂μ) + (∫ x, (prices n).dyadic 0 x ∂ν) + (prices n).normBudget 0 ≤
    Box.copies (Box.balanced left right n) n *
      ((∫ z, (P.arch h z).value i.p (sector (T.map (P.emb z)) i.x) ∂μ) + i.p*P.fin h i)
  restored : ∀ n, Box.copies (Box.balanced left right n) n * (i.p*P.W h g i) ≤
    (prices n).recovery (Fintype.card (Box.Edge (Box.balanced left right n) n)) +
      2*Box.missed (Box.balanced left right n) n*g*Real.log 2

theorem measuredBoxes [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hb : ∀ h, 0 < h → ∀ g, 0 < g → ∀ i, Nonempty (P.BoxPrices ν h g i)) : P.MeasuredBoxes := by
  intro h hh g hg i
  obtain ⟨B⟩ := hb h hh g hg i
  rw [← Nat.cast_pow]
  exact Box.of_prices (pow_pos P.pivots.dim _) B.left_dim B.right_dim B.prices B.initial B.restored

end Matrices.Prices
end
end ZilberPink.Thermal
