import ZilberPink.BKUVectorVisibility

/-!
# Detection at a single positive depth per point

The depth may vary with the point and the chosen integral marking.
Only its upper bound is required to be subpower in the chart budget.
-/

namespace ZilberPink.Coordinates.Variation

open Tensor.BKUDetector Filter Precision
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
    {M : ProjectiveModel X n} {V : Variation M r} {A : Set X}

def VisiblePointBits (V : Variation M r) (A : Set X) : Prop :=
  ∃ (z : X) (H : ℕ → ℕ), Subpower atTop H id ∧
    ∀ᶠ b : ℕ in atTop, ∀ x ∈ A, let Z := M.pointsOf (fun _ => x) 0
      Z ∈ M.chartBounded b → ∃ (t : V.GenericMark z Z) (L : ℕ),
        0 < L ∧ L ≤ H b ∧ Visible t.group Set.univ V.testFormat.1 V.testFormat.2 L

theorem ShortPointBits.of_lifting (z : X) {H : ℕ → ℕ} (hH : Subpower atTop H id)
    (h : ∀ᶠ b : ℕ in atTop, ∀ x ∈ A, let Z := M.pointsOf (fun _ => x) 0
      Z ∈ M.chartBounded b → ∃ (t : V.GenericMark z Z) (L : ℕ),
        0 < L ∧ L ≤ H b ∧ VectorLifting t.group V.testFormat.1 V.testFormat.2 L) :
    V.ShortPointBits A := by
  let q := width r V.testFormat.1 V.testFormat.2
  apply ShortPointBits.of_format z ((subpower_const tendsto_id q).mul hH)
  filter_upwards [h] with b hb x hx Z hZ
  obtain ⟨t,L,hL,hb,ht⟩ := hb x hx hZ
  exact ⟨t,(ht.short hL).mono (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left q hb))⟩

theorem VisiblePointBits.short (h : V.VisiblePointBits A) : V.ShortPointBits A := by
  obtain ⟨z,H,hH,h⟩ := h
  refine ShortPointBits.of_lifting z hH ?_
  filter_upwards [h] with b hb x hx Z hZ
  obtain ⟨t,L,hL,hl,ht⟩ := hb x hx hZ
  exact ⟨t,L,hL,hl,ht.lifting⟩

theorem VisiblePointBits.of_detection (z : X) {H : ℕ → ℕ} (hH : Subpower atTop H id)
    (h : ∀ᶠ b : ℕ in atTop, ∀ x ∈ A, let Z := M.pointsOf (fun _ => x) 0
      Z ∈ M.chartBounded b → ∃ (t : V.GenericMark z Z) (S : Set (Operator r)),
        DetectsWithLoss t.group S V.testFormat.1 V.testFormat.2 (H b)) :
    V.VisiblePointBits A := by
  refine ⟨z,fun b => 1+H b,(subpower_const tendsto_id 1).add tendsto_id hH,?_⟩
  filter_upwards [h] with b hb x hx Z hZ
  obtain ⟨t,S,ht⟩ := hb x hx hZ
  refine ⟨t,1+H b,by omega,le_rfl,fun u v hu hn hv => ?_⟩
  obtain ⟨T,_,hT⟩ := ht.visible (Nat.le_add_left (H b) 1) u v hu hn hv
  exact ⟨T,Set.mem_univ _,hT⟩

end
end ZilberPink.Coordinates.Variation
