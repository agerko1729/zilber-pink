import ZilberPink.DisjointCuspDivisors

/-!
# Curves with arithmetic envelope of codimension at most one in the special hull

A point drop on the original curve lifts, off a proper closed
subset, to a drop of codimension at most one in the envelope.
Only the latter divisors require a uniform correspondence bound.
-/

namespace ZilberPink.Legendre.DisjointCusp

open Set Coordinates Factors ModelObj TriangleCusp AffineLine
noncomputable section

variable {I : Type} [Finite I] {S : ModelObj} {f : I → S.X → Space twice}
    {W : WeightedVariation S.M 1} (P : Parameters W (values f))
    (hf : ∀ i, S.M.RegularInCharts line.M (f i)) (hi : Function.Injective (values f))
    (hS : S.M.StableOverAlgebraics) (he : ∀ (σ : ArithmeticAut) x, values f (hS.act σ x) = σ ∘ values f x)
    {Y : Subvariety S.X}
include P hf hi he in
theorem finite_curve (hd : sdim Y ≤ 1) (ha : W.V.data.a Y ≤ sdim (hS.envelope Y) + 1) :
    (optima W.V.data.e (inside (Y : Set S.X))).Finite := by
  have h := P.arithmeticSpecials hS he
  have hb : W.V.data.e (hS.envelope Y) ≤ 1 := by rw [Variation.source_defect_sdim,h.domain_envelope]; omega
  obtain ⟨D,hD,hn,ht⟩ := bound_divisors P hf hi hb
  exact (h.of_gain hS hD hn (fun Z hZ _ hd' he => ht Z hZ (by omega) he)).finite_curve hd

abbrev stable (k : ℕ) := origin.power_stable line origin_stable stable_line k

theorem ordinary_finite_curve (k : ℕ) (Y : Subvariety (power k).X)
    (hd : sdim Y ≤ 1) (ha : (joint k).V.data.a Y ≤ sdim ((stable k).envelope Y) + 1) :
    (optima (joint k).V.data.e (inside (Y : Set (power k).X))).Finite :=
  finite_curve (standardParameters.power origin line k) (external_regular origin line k regular_axis_gain)
    (values_ordinary_injective k) (stable k) (external_act origin line origin_stable stable_line values_axis_act k) hd ha

theorem ordinary_finite_divisors (k : ℕ) (Y : Subvariety (power k).X) (hd : (joint k).V.data.e Y ≤ 1) :
    {Z | Z ≤ Y ∧ sdim Y ≤ sdim Z + 1 ∧ (joint k).V.data.e Z < (joint k).V.data.e Y}.Finite :=
  finite_divisors (standardParameters.power origin line k) (external_regular origin line k regular_axis_gain)
    (values_ordinary_injective k) hd

end
end ZilberPink.Legendre.DisjointCusp
