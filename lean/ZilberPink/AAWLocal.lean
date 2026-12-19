import ZilberPink.AAWInputs

/-!
# Intrinsic height estimates on an arithmetic input
-/

namespace ZilberPink.Coordinates.Variation

open Filter

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) (A : Set X)

/-- At any growing scale, arithmetic subvarieties of the input
with low cuts and subpower chart cost have subpower intrinsic height. -/
def HasIntrinsicEstimate : Prop :=
  ∀ (I : Ultrafilter ℕ) (u : ℕ → ℕ) (Z : ℕ → Subvariety X),
    (I : Filter ℕ) ≤ atTop → Tendsto u (I : Filter ℕ) atTop →
    (∀ i, (Z i : Set X) ⊆ A ∧ Chow.DefinedOverAlgebraics M.chow (Z i : Set X)) →
    M.HasLowCuts I u Z → Subpower I (M.chartCost ∘ Z) u → Subpower I (V.intrinsicHeight ∘ Z) u

variable {V A}

theorem hasIntrinsicEstimate_of_polynomial {C : ℝ} {N : ℕ}
    (h : ∀ Z : Subvariety X, (Z : Set X) ⊆ A → Chow.DefinedOverAlgebraics M.chow (Z : Set X) →
      (V.intrinsicHeight Z : ℝ) ≤ C * (1 + (M.chartCost Z : ℝ))^N) :
    V.HasIntrinsicEstimate A := by
  intro I u Z _ hu hz _ hc
  exact hc.of_polynomial_le hu (C := C) (N := N) (.of_forall fun a => h _ (hz a).1 (hz a).2)

theorem HasIntrinsicEstimate.mono (h : V.HasIntrinsicEstimate A) {B : Set X} (hb : B ⊆ A) :
    V.HasIntrinsicEstimate B :=
  fun I u Z hI hu hz => h I u Z hI hu (fun i => ⟨(hz i).1.trans hb,(hz i).2⟩)

end ZilberPink.Coordinates.Variation
