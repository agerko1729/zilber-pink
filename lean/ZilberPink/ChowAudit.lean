import ZilberPink.TangentsConverse

/-!
# Logical strength of the polynomial comparison hypotheses

For fixed coordinates, nonnegative dimensions and a controlling cost,
the estimates are equivalent to finiteness and describability of all
optima. In the reverse implication an optimum supplies its own
ordinary witness, and a finite set cannot contain a sequence of
unbounded cost. If the cost is free, take the least description size.
This cost makes no comparison with an arithmetic height.
-/

namespace ZilberPink.Chow

open Set

variable {P : Type} (T : Presentation P)

theorem bounded_mono : Monotone (bounded T) := by
  intro k l h Z hZ
  obtain ⟨i, hi, f, hf, rfl⟩ := Set.mem_iUnion₂.mp hZ
  exact Set.mem_iUnion₂.mpr ⟨i, hi, f, HeightBox.forms_mono _ h hf, rfl⟩

/-- Least polynomial description bound, extended by zero outside
the class of described loci. -/
noncomputable def descriptionCost (Z : Set P) : ℕ := by
  classical
  exact if h : ∃ k, Z ∈ bounded T k then Nat.find h else 0

theorem descriptionCost_le_iff {Z : Set P} (hZ : Z ∈ described T) (k : ℕ) :
    descriptionCost T Z ≤ k ↔ Z ∈ bounded T k := by
  classical
  have h : ∃ l, Z ∈ bounded T l := Set.mem_iUnion.mp hZ
  simp only [descriptionCost, dif_pos h]
  exact ⟨fun hl => bounded_mono T hl (Nat.find_spec h), Nat.find_min' h⟩

theorem controls_descriptionCost (U : Set (Set P)) : Controls T U (descriptionCost T) :=
  fun k => ⟨k, fun _ hZ h => (descriptionCost_le_iff T hZ.2 k).mp h⟩

theorem exists_controls (U : Set (Set P)) : ∃ B : Set P → ℕ, Controls T U B :=
  ⟨descriptionCost T, controls_descriptionCost T U⟩

variable {T} {a d : Set P → ℤ} {U : Set (Set P)} {B H : Set P → ℕ}

/-- For a fixed presentation, a given controlling cost and any
auxiliary cost, the comparison assumptions have this exact strength. -/
theorem estimates_iff (ha : ∀ Z ∈ U, 0 ≤ a Z) (hd : ∀ Z ∈ U, 0 ≤ d Z)
    (hc : ∀ Z ∈ U, Z ⊆ T.ambient) (hB : Controls T U B) :
    Estimates T a d U B H ↔
      (optima (fun Y => a Y - d Y) U).Finite ∧ optima (fun Y => a Y - d Y) U ⊆ described T := by
  constructor
  · intro h
    exact ⟨h.comparison.finite, fun _ hZ => (h.comparison.algebraic hZ).2⟩
  · rintro ⟨hfin, hdesc⟩
    refine ⟨hc, hB, ?_, ?_⟩
    · intro Z hZ
      refine ⟨Z, hZ.1, hdesc hZ, le_rfl, ?_⟩
      exact (tangents_iff_rank (hd Z hZ.1) (ha Z hZ.1)).mpr (le_of_eq (add_comm _ _))
    · intro Z hopt hhigh
      obtain ⟨n, hn⟩ := (hfin.image B).bddAbove
      have hle : B (Z n) ≤ n := hn ⟨Z n, (hopt n).1, rfl⟩
      have := hhigh n
      omega

/-- Allowing arbitrary costs still requires every optimum to have
an algebraic polynomial description in the fixed presentation. -/
theorem exists_estimates_iff (ha : ∀ Z ∈ U, 0 ≤ a Z) (hd : ∀ Z ∈ U, 0 ≤ d Z)
    (hc : ∀ Z ∈ U, Z ⊆ T.ambient) :
    (∃ B H : Set P → ℕ, Estimates T a d U B H) ↔
      (optima (fun Y => a Y - d Y) U).Finite ∧ optima (fun Y => a Y - d Y) U ⊆ described T := by
  constructor
  · rintro ⟨B, H, h⟩
    exact (estimates_iff ha hd hc h.controls).mp h
  · intro h
    exact ⟨descriptionCost T, fun _ => 0,
      (estimates_iff ha hd hc (controls_descriptionCost T U)).mpr h⟩

end ZilberPink.Chow
