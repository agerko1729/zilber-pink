import ZilberPink.LowFamilyMoving
import ZilberPink.LowFamilyModel
import ZilberPink.LowFamilyMeagre

/-!
# Geometric orbit finiteness simultaneously for every variation outside a meagre exceptional set
-/

namespace ZilberPink.Energy.Characters

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates PathCover Fuchsian Fuchsian.Infinitesimal

namespace Family

variable {B : Type} [TopologicalSpace B] {q r : ℕ} (D : Family B q) {x y : B}

open BoundaryFamily Equations.Filtered AffineLine
variable {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
    {b c d : (D.sheets (Mat r)).Total} {S : Set (Path (D.X b.proj).w (D.X b.proj).w)}

variable {L : Mat r}

open Configuration Equations.Filtered.Exceptional
variable {k n l : ℕ}

variable {T : ModelObj} (F : Family T.M.Points q) {j : Fin T.n} {s : Fin q → Fin T.n}

/-- A single exceptional set for all integral variations in
all ranks. The set is small in the analytic sense. It is
not asserted to lie in a countable union of algebraic sets. -/
def exceptionalParameters (T : ModelObj) (j : Fin T.n) :=
  {x : T.M.Points | T.M.chart j (T.M.value x) ∈ lowTuples T.n (Order.height (whole T.X)).toNat}

theorem exceptional_meagre (ht : T.M.StableOverAlgebraics) (hj : ∀ z, T.M.rep z j ≠ 0) :
    IsMeagre (exceptionalParameters T j) ∧ Dense (exceptionalParameters T j)ᶜ := by
  have hc : Continuous (T.M.chart j ∘ T.M.value) := continuous_iff_continuousAt.mpr
    fun z => T.M.continuousAt_chart (hj (T.M.value z))
  let k := (Order.height (whole T.X)).toNat
  have hh (U) (hU : LowerDimension.Small k U) : Dense ((T.M.chart j ∘ T.M.value) ⁻¹' U)ᶜ :=
    model_dense ht T.smooth.2 hj hU
  exact ⟨(small_lowTuples k).meagre_preimage hc hh,hh _ (small_lowTuples k)⟩

theorem exceptional_countable (hj : ∀ z, T.M.rep z j ≠ 0) (h : (Order.height (whole T.X)).toNat ≤ 1) :
    (exceptionalParameters T j).Countable := by
  have hi : Injective (T.M.chart j ∘ T.M.value) := by
    intro x y he
    exact congrArg T.M.point (T.M.eq_of_chart_eq (hj _) (hj _) he)
  exact ((small_lowTuples _).countable h).preimage hi

/-- The base is a smooth irreducible stable model in a single
affine chart. The pole list consists of coordinate functions.
The character action is by the fundamental group of the base. -/
theorem finite_hodge_on_model (ht : T.M.StableOverAlgebraics) (hj : ∀ z, T.M.rep z j ≠ 0)
    (hp : ∀ z, deleted s (T.M.chart j z) = (F.X (T.M.point z)).P)
    (hm : F.stationary) (hx : F.arithmeticMark) {y : T.M.Points}
    (hy : y ∉ exceptionalParameters T j) (V : Variation (model (F.X y).P) r) :
    F.FiniteHodgeOrbit y V := by
  letI := T.smooth.2.locPathConnected_points
  have ha : F.regularPoles := model_atlas ht T.smooth.2 hj hp
  obtain ⟨E,hE,_,_⟩ := model_patch ht T.smooth.2 hj (P := fun z => (F.X z).P) hp (T.M.value y)
  exact F.finite_hodge_off_low V hm hx ha E (by rw [hE]; exact hy)

end Family
end
end ZilberPink.Energy.Characters
