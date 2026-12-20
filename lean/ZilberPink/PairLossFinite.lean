import ZilberPink.PairLossBound

/-!
# Optimal subvarieties for a finite sum

On a base of dimension at most d it suffices to test
sums of at most 2(d+1) members of the given list.
On a closed irreducible curve in a larger base the
same test uses at most four members.
-/

namespace ZilberPink.Coordinates.PairLoss

open WeightedVariation Set CMSweep
noncomputable section
variable {B : ModelObj} {w : ℤ}
local notation "W" => WeightedVariation B.M w
variable (L : List (WeightedVariation B.M w))

theorem finiteOptima_iff (n : ℕ) (hd : sdim (whole B.X) < n) :
    (sum L).V.FiniteOptima ↔ ∀ K : List W, K ⊆ L → K.length ≤ 2 * n → (sum K).V.FiniteOptima := by
  letI := B.M.noetherian
  have hh (Y : Subvariety B.X) := boundsDrops_iff L n (((sdim_strictMono B.smooth.1).monotone (le_whole Y)).trans_lt hd)
  constructor
  · intro h K hk hn
    exact NonDenseDrops.finite_optima fun Y => (hh Y).mp (Variation.boundsDrops_of_finite (h _ Y.isClosed)) K hk hn
  intro h
  exact NonDenseDrops.finite_optima fun Y =>
    (hh Y).mpr fun K hk hn => Variation.boundsDrops_of_finite (h K hk hn _ Y.isClosed)

theorem arithmeticCompetitors_iff (hs : B.M.StableOverAlgebraics) (n : ℕ) (hd : sdim (whole B.X) < n) :
    ArithmeticCompetitors (sum L).V ↔ ∀ K : List W, K ⊆ L → K.length ≤ 2 * n → ArithmeticCompetitors (sum K).V := by
  simp only [CMSweep.arithmeticCompetitors_iff hs]
  have hh (Y : Subvariety B.X) :=
    boundsArithmeticDrops_iff L n (((sdim_strictMono B.smooth.1).monotone (le_whole Y)).trans_lt hd)
  exact ⟨fun h K hk hn Y hy => (hh Y).mp (h Y hy) K hk hn,
    fun h Y hy => (hh Y).mpr fun K hk hn => h K hk hn Y hy⟩

theorem curve_iff (Y : Subvariety B.X) (hd : sdim Y ≤ 1) :
    (optima (sum L).V.data.e (inside (Y : Set B.X))).Finite ↔ ∀ K : List W, K ⊆ L → K.length ≤ 4 →
      (optima (sum K).V.data.e (inside (Y : Set B.X))).Finite := by
  have hh := boundsDrops_iff L (Y:=Y) 2 (by omega)
  exact ⟨fun h K hk hn => ((hh.mp (Variation.boundsDrops_of_finite h)) K hk hn).finite_curve hd,
    fun h => (hh.mpr (fun K hk hn => Variation.boundsDrops_of_finite (h K hk hn))).finite_curve hd⟩

end
end ZilberPink.Coordinates.PairLoss
