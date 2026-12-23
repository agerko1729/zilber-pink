import ZilberPink.Slicing.Count
import ZilberPink.BKUBranchDivisors

/-!
# Counting atypical divisors

The period-defect inequality costs at least two orbit dimensions.
The singularity condition can add finitely many other divisors.
-/

namespace ZilberPink.Coordinates

open Set DomainQuotient RationalAdvance
noncomputable section

variable {B : ModelObj} {r : ℕ} (V : Variation B.M r) {z : B.X}
local notation "S" => whole B.X

namespace Slicing

theorem lossTwo_eq_divisors (hn : OrbitLoss.MonodromyLevelAbove (B := B) V z 1) :
    lossTwo (B := B) V = divisors (B := B) V := by
  refine Subset.antisymm (lossTwo_subset V) ?_
  rintro Z ⟨hd, ha⟩
  have h := OrbitLoss.ne_one_of_level V hn Z
  exact ⟨hd, by omega⟩

theorem loss_two_of_period_defect {Z : Subvariety B.X} (h : V.data.δ Z < V.data.δ S) :
    V.data.a Z + 2 ≤ V.data.a S := by
  change V.data.a Z - V.data.p Z < V.data.a S - V.data.p S at h
  have hle := V.period_mono (le_whole Z)
  have hne : V.data.p Z ≠ V.data.p S := by
    intro he
    have hg := V.group_eq_of_full_period B.smooth he
    have ha := V.domain_eq_smooth B.smooth (le_whole Z) hg
    omega
  omega

end Slicing

namespace BKU

open Slicing
variable {Γ : Subgroup (RationalChange r)} (hg : V.monodromyGroup z ≤ Γ)
    (hl : V.DomainLevel B.smooth z Γ) (hp : IsProperMap (V.hodgePeriodMap hg B.smooth))

def atypicalDivisors := hypersurfaces B ∩ atypical V hg

include hl hp

theorem finite_divisor_exceptions :
    (atypicalDivisors (B := B) V hg \ lossTwo (B := B) V).Finite := by
  have h := V.domainGeometry B.smooth hg hl
  refine (finite_in_closed B h.2.1 h.2.2).subset ?_
  rw [atypicalDivisors, atypical_eq V hg B.smooth hl hp, V.atypicalBySheaf_eq,
    V.atypicalByDimension_eq B.smooth hg hl, Variation.chosenCombined,
    V.chosenImageNumerical_eq, V.imageNumerical_eq_smooth B.smooth]
  rintro Z ⟨⟨hd, ha | ⟨_, hs⟩⟩, hn⟩
  · exact (hn ⟨hd, loss_two_of_period_defect V ha.2⟩).elim
  exact ⟨image_subset_iff.mp hs, (show sdim Z + 1 = sdim S from hd).ge⟩

theorem finite_atypical_divisors (hf : (lossTwo (B := B) V).Finite) :
    (atypicalDivisors (B := B) V hg).Finite := by
  refine ((finite_divisor_exceptions V hg hl hp).union hf).subset fun Z hx => ?_
  by_cases h : Z ∈ lossTwo (B := B) V
  · exact .inr h
  exact .inl ⟨hx, h⟩

private theorem count_divisors (D : Subvariety B.X → ℕ) (ε : ℝ) (hε : 0 < ε)
    (h : ∃ C : ℝ, 0 < C ∧ ∀ H : ℝ, 1 ≤ H →
      let T := {Z ∈ lossTwo (B := B) V | (D Z : ℝ) ≤ H}
      T.Finite ∧ (T.ncard : ℝ) ≤ C * H ^ ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ H : ℝ, 1 ≤ H →
      let T := {Z ∈ atypicalDivisors (B := B) V hg | (D Z : ℝ) ≤ H}
      T.Finite ∧ (T.ncard : ℝ) ≤ C * H ^ ε := by
  let E := atypicalDivisors (B := B) V hg \ lossTwo (B := B) V
  have he : E.Finite := finite_divisor_exceptions V hg hl hp
  obtain ⟨C, hc, hf⟩ := h
  refine ⟨C + E.ncard, by positivity, ?_⟩
  intro H hH T
  let R := {Z ∈ lossTwo (B := B) V | (D Z : ℝ) ≤ H}
  obtain ⟨hr, hb⟩ := hf H hH
  have ht : T ⊆ R ∪ E := by
    rintro Z ⟨hz, hD⟩
    by_cases hw : Z ∈ lossTwo (B := B) V
    · exact .inl ⟨hw, hD⟩
    exact .inr ⟨hz, hw⟩
  have hfin := hr.union he
  have hn := (ncard_le_ncard ht hfin).trans (ncard_union_le R E)
  refine ⟨hfin.subset ht, (Nat.cast_le.mpr hn).trans ?_⟩
  rw [Nat.cast_add, add_mul]
  exact add_le_add hb (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hH hε.le))

theorem count_divisor_denominator (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ H : ℝ, 1 ≤ H →
      let T := {Z ∈ atypicalDivisors (B := B) V hg | (lieDenominator V Z : ℝ) ≤ H}
      T.Finite ∧ (T.ncard : ℝ) ≤ C * H ^ ε :=
  count_divisors V hg hl hp _ ε hε (Slicing.count_denominator V ε hε)

theorem count_divisor_intrinsic (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ H : ℝ, 1 ≤ H →
      let T := {Z ∈ atypicalDivisors (B := B) V hg | (V.intrinsicHeight Z : ℝ) ≤ H}
      T.Finite ∧ (T.ncard : ℝ) ≤ C * H ^ ε :=
  count_divisors V hg hl hp _ ε hε (Slicing.count_intrinsic V ε hε)

end BKU
end
end ZilberPink.Coordinates
