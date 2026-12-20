import ZilberPink.BKUAnchorSelect
import ZilberPink.BKUAnchorGrowth

/-!
# Bounding the joint arithmetic excess without a distinctness assumption
-/

namespace ZilberPink.Coordinates.RelativeExcess

open Function Set Filter
open scoped Topology
noncomputable section

open ProjectiveModel OwnEnvelope

open ModelObj WeightedVariation
variable {B : ModelObj} {w : ℤ} (hb : B.M.StableOverAlgebraics) (W : WeightedVariation B.M w)

theorem bounded_gain (h : (points W).Finite) :
    ∃ c : ℤ, ∀ l : List B.X, (∀ x ∈ l, x ∈ points W) → gain hb W l ≤ c := by
  classical
  refine ⟨gain hb W h.toFinset.toList,fun l hl => (gain_dimension_mono hb W ?_).1⟩
  intro x hx
  exact Finset.mem_toList.mpr (h.mem_toFinset.mpr (hl x hx))

/-- A single arity with a strict bound suffices. Entries may
repeat, so the positive-arity test is nonvacuous whenever an
optimal point exists. -/
def OneArity : Prop :=
  ∃ n : ℕ, 0 < n ∧ ∀ l : List B.X, l.length = n → (∀ x ∈ l, x ∈ points W) → value hb W l < (n:ℤ)

theorem oneArity_of_bounded_gain (h : ∃ c : ℤ, ∀ l : List B.X, (∀ x ∈ l, x ∈ points W) → gain hb W l ≤ c) :
    OneArity hb W := by
  obtain ⟨c,hc⟩ := h
  refine ⟨c.toNat+1,by omega,fun l _ hl => ?_⟩
  have ht := hc l hl
  have hd : 0 ≤ dimension hb l := Int.natCast_nonneg _
  rw [value_eq]
  omega

theorem growth_of_oneArity (h : OneArity hb W) : GrowthTest hb W := by
  obtain ⟨n,hn,h⟩ := h
  exact ⟨n,hn,fun l hl _ hm => ⟨l,List.Sublist.refl l,by rw [hl];exact h l hl hm⟩⟩

theorem finite_iff_oneArity (h : RationalSweep.ArithmeticTest) : (points W).Finite ↔ OneArity hb W :=
  ⟨fun hf => oneArity_of_bounded_gain hb W (bounded_gain hb W hf),
    fun ht => (finite_iff_growth hb W h).mpr (growth_of_oneArity hb W ht)⟩

theorem finite_iff_bounded_gain (h : RationalSweep.ArithmeticTest) :
    (points W).Finite ↔ ∃ c : ℤ, ∀ l : List B.X, (∀ x ∈ l, x ∈ points W) → gain hb W l ≤ c :=
  ⟨bounded_gain hb W,fun ht => (finite_iff_oneArity hb W h).mpr (oneArity_of_bounded_gain hb W ht)⟩

/-- The reference list may contain arbitrary points. -/
theorem finite_iff_saturated (h : RationalSweep.ArithmeticTest) :
    (points W).Finite ↔ ∃ l : List B.X, ∀ x ∈ points W, value hb W (x :: l) ≤ value hb W l := by
  classical
  constructor
  · intro hf
    let l := hf.toFinset.toList
    refine ⟨l,fun x hx => (value_eq_of_entries hb W ?_).le⟩
    intro y
    have ht : x ∈ l := Finset.mem_toList.mpr (hf.mem_toFinset.mpr hx)
    simp only [List.mem_cons]
    exact ⟨fun hz => hz.elim (fun he => he.symm ▸ ht) id,Or.inr⟩
  rintro ⟨l,hl⟩
  exact (finite_no_increase hb W l h).subset (fun x hx => ⟨hx,hl x hx⟩)

end
end ZilberPink.Coordinates.RelativeExcess
