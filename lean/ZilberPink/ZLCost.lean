import ZilberPink.ZLCut
import ZilberPink.HeightCost

/-!
# Least affine test budget for a component

No bound on the number of equations in a list is required.
There are only finitely many subsets of a bounded test set.
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open Filter Set MvPolynomial Precision

variable {X : Type} [TopologicalSpace X] {n : ℕ} (M : ProjectiveModel X n)

/-- Zero when no such presentation exists. -/
noncomputable def chartCost (Z : Subvariety X) : ℕ :=
  sInf {k | Z ∈ M.chartBounded k}

theorem chartCost_le_iff {Z : Subvariety X} (hZ : Chow.DefinedOverAlgebraics M.chow (Z : Set X)) (k : ℕ) :
    M.chartCost Z ≤ k ↔ Z ∈ M.chartBounded k := by
  have h : {k | Z ∈ M.chartBounded k}.Nonempty := M.exists_chartBounded hZ
  exact ⟨fun hl => M.chartBounded_mono hl (Nat.sInf_mem h),fun hz => Nat.sInf_le hz⟩

/-- Monotone control of the incidence height as used by
`OptimalGraphEstimates.height`. This bound is non-effective. -/
theorem chartCost_height :
    ∃ f : ℕ → ℕ, Monotone f ∧ ∀ Z : Subvariety X, Chow.DefinedOverAlgebraics M.chow (Z : Set X) →
      (Z : Set X) ∈ Chow.heightBounded M.chow (f (M.chartCost Z)) := by
  classical
  let S := fun k => (M.chartBounded_finite k).toFinset
  let H := fun Z : Subvariety X => Chow.heightCost M.chow (Z : Set X)
  refine ⟨fun k => (S k).sup H,?_,?_⟩
  · intro i j hij
    apply Finset.sup_le
    intro Z hz
    apply Finset.le_sup (f := H)
    exact (M.chartBounded_finite j).mem_toFinset.mpr
      (M.chartBounded_mono hij ((M.chartBounded_finite i).mem_toFinset.mp hz))
  intro Z hz
  obtain ⟨x,_⟩ := Z.isIrreducible.1
  have hd := Chow.described_of_definedOverAlgebraics (M.coordinates_pos x) hz
  apply (Chow.heightCost_le_iff M.chow hd _).mp
  exact Finset.le_sup (f := H) ((M.chartBounded_finite _).mem_toFinset.mpr
    ((M.chartCost_le_iff hz _).mp le_rfl))

theorem subpower_chartCost {l : Filter ℕ} {u : ℕ → ℕ} {Y : ℕ → Subvariety X}
    {j : ℕ → Fin n} {E : ℕ → Finset (MvPolynomial (Fin n) ℂ)}
    (hE : LowHeightList l u E)
    (h : ∀ᶠ a in l, (∃ y ∈ (Y a : Set X), M.rep y (j a) ≠ 0) ∧
      Y a ∈ maximalMembers (inside (M.chartCut (j a) (E a)))) :
    Subpower l (M.chartCost ∘ Y) u ∧ ∀ᶠ a in l, ∃ k, Y a ∈ M.chartBounded k := by
  obtain ⟨b,hb,he⟩ := hE.exists_budget
  have hk : ∀ᶠ a in l, Y a ∈ M.chartBounded (b a) :=
    (h.and he).mono fun a ha => ⟨j a,E a,ha.1.1,ha.2,ha.1.2⟩
  refine ⟨fun k => ?_,hk.mono fun a ha => ⟨b a,ha⟩⟩
  filter_upwards [hk,hb k] with a ha hle
  exact (Nat.pow_le_pow_left (show M.chartCost (Y a) ≤ b a from Nat.sInf_le ha) _).trans hle

end ZilberPink.Coordinates.ProjectiveModel
