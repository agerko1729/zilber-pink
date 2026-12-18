import Mathlib.Analysis.Real.Cardinality
import ZilberPink.RepresentativeCriterion
import ZilberPink.WeightTwoLine

/-!
# Choosing the comparison matrix of a constant line

The constant variation of type (1,1) admits any nonzero comparison
scalar if the marked filtration frame is its inverse. The de Rham
filtration frame remains the identity and the connection remains
zero. This construction makes no period interpretation of the scalar.
-/

namespace ZilberPink.Coordinates.WeightTwoLine

open Filter
open scoped Topology

noncomputable section

private theorem mem_step {A : Mat 1} (ha : A.det ≠ 0) (p : ℤ) (u : Vec 1) :
    u ∈ step (fun _ => 1) A p ↔ p ≤ 1 ∨ u = 0 := by
  by_cases h : p ≤ 1
  · refine iff_of_true ?_ (Or.inl h)
    exact (mem_step_iff _ _ (isUnit_iff_ne_zero.mpr ha) _ _).mpr fun _ hn => (hn h).elim
  constructor
  · rintro ⟨v, hv, he⟩
    have hz : v = 0 := funext fun i => hv i h
    exact Or.inr (by rw [← he, hz, Matrix.mulVec_zero])
  · rintro (hh | rfl)
    · exact (h hh).elim
    · exact zero_in_columnSpace _ _

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n s : ℕ}
    {M : ProjectiveModel X n} {x : X} (L : M.ImmersedPlot (whole X) x s)

/-- A constant comparison, with identity de Rham filtration frame
and a trivial connection on the given plot. -/
def scalarPatch (A : Mat 1) (ha : A.det ≠ 0) : (variation M).ArithmeticPatch L where
  i := x
  mem := Set.mem_univ x
  S := fun _ => A⁻¹
  frame := by
    have hi := isUnit_iff_ne_zero.mp (A.isUnit_nonsing_inv_det (isUnit_iff_ne_zero.mpr ha))
    refine ⟨fun _ _ => analyticAt_const, ?_, ?_⟩
    · refine Eventually.of_forall fun _ => ⟨hi, fun p => ?_⟩
      change step (fun _ => 1) A⁻¹ p = step (fun _ => 1) 1 p
      ext u
      rw [mem_step hi, mem_step (A := 1) (by simp)]
    · intro v j
      have hz : (fun i => tangent (fun _ : Vec s => A⁻¹) v i j) = 0 := by
        ext i
        simp [tangent]
      rw [hz]
      exact zero_in_columnSpace _ _
  c := fun _ => A
  analytic := fun _ _ => analyticAt_const
  invertible := ha
  deRham := by
    refine ⟨fun _ _ => 0, ?_, ?_, ?_⟩
    · intro i j
      change RegularOverAlgebraics _ (fun _ => (A * A⁻¹) i j)
      rw [A.mul_nonsing_inv (isUnit_iff_ne_zero.mpr ha), Subsingleton.elim j i, Matrix.one_apply_eq]
      simpa using RegularOverAlgebraics.polynomial (z := M.chart L.j ∘ L.g) 1
    · intro k i j
      simpa using RegularOverAlgebraics.polynomial (z := M.chart L.j ∘ L.g) 0
    · refine Eventually.of_forall fun t a => ?_
      simp only [smul_zero, Finset.sum_const_zero, zero_mul, neg_zero]
      ext i j
      change fderiv ℂ (fun _ : Vec s => A i j) t a = 0
      simp

private theorem exists_scalar : ∃ A : Mat 1, A.det ≠ 0 ∧ ¬ IsAlgebraic ℚ (A 0 0) := by
  have h : ∃ t : ℝ, ¬ IsAlgebraic ℚ (t : ℂ) := by
    by_contra! ha
    apply Set.not_countable_univ (α := ℝ)
    exact ((Algebraic.countable ℚ ℂ).preimage Complex.ofReal_injective).mono fun t _ => ha t
  obtain ⟨t, ht⟩ := h
  refine ⟨fun _ _ => (t : ℂ), ?_, ht⟩
  rw [Matrix.det_fin_one]
  exact fun h => ht (h.symm ▸ isAlgebraic_zero)

/-- A transcendental scalar realizes the representative condition
for every subvariety in a stable model. -/
theorem scalarPatch_hasRepresentatives (hM : M.StableOverAlgebraics) (Z : Subvariety X)
    (A : Mat 1) (hA : A.det ≠ 0) (ha : ¬ IsAlgebraic ℚ (A 0 0)) :
    (scalarPatch L A hA).HasRepresentatives hM Z :=
  (scalarPatch L A hA).hasRepresentatives_of_transcendental_constant hM Z
    (Eventually.of_forall fun _ => rfl) ha

/-- For any source with a full-dimensional immersed plot here, the
identity comparison fails while a transcendental scalar succeeds. -/
theorem exists_comparisons (hM : M.StableOverAlgebraics) {Z : Subvariety X}
    (T : M.ImmersedPlot Z x (Order.height Z).toNat) :
    ¬ (patch L).HasRepresentatives hM Z ∧
    ∃ (A : Mat 1) (hA : A.det ≠ 0), ¬ IsAlgebraic ℚ (A 0 0) ∧
      ∀ W : Subvariety X, (scalarPatch L A hA).HasRepresentatives hM W := by
  obtain ⟨A, hA, ha⟩ := exists_scalar
  exact ⟨not_hasRepresentatives L hM Z T, A, hA, ha, fun W => scalarPatch_hasRepresentatives L hM W A hA ha⟩

/-- Both outcomes occur for the same variation and the same plot
of the affine line, with identity de Rham filtration frame and zero
connection. -/
theorem affineLine_comparisons :
    let X := AffineLine.Space ∅
    let M := AffineLine.model ∅
    ∃ (x : X) (L : M.ImmersedPlot (whole X) x (Order.height (whole X)).toNat),
      ¬ (patch L).HasRepresentatives stable_line (whole X) ∧
      ∃ (A : Mat 1) (hA : A.det ≠ 0), ¬ IsAlgebraic ℚ (A 0 0) ∧
        ∀ Z : Subvariety X, (scalarPatch L A hA).HasRepresentatives stable_line Z := by
  obtain ⟨x, _, ⟨L⟩⟩ := (AffineLine.model ∅).exists_immersedPlot (whole _)
  exact ⟨x, L, exists_comparisons L stable_line L⟩

end
end ZilberPink.Coordinates.WeightTwoLine
