import ZilberPink.AAWScale
import ZilberPink.AARDisplaced
import ZilberPink.AATLie

/-!
# Comparison hypotheses at the intrinsic scale

The local condition concerns separated samples at immersed
points. It allows the arithmetic patch and exponent to depend
on the sequence. The height estimate is requested only for
optimal sequences which already have low cuts and small chart
cost. Descent of the optima is an independent requirement.
-/

namespace ZilberPink.Coordinates.Variation

open Filter
open scoped Topology

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r)

/-- At arbitrarily large precision exponents a comparison patch
admits horizontal representatives with Lie lifts for the indicated
separated sample sequences tending to this point. -/
def SamplingComparison (I : Ultrafilter ℕ) (u : ℕ → ℕ) (Z : ℕ → Subvariety X) (x : X) : Prop :=
  ∀ h : ℝ, ∃ g : ℝ, h < g ∧ ∃ (d : ℕ) (L : M.ImmersedPlot (whole X) x d) (D : V.ArithmeticPatch L),
    ∀ y : ℕ → X, Tendsto (M.point ∘ y) (I : Filter ℕ) (𝓝 (M.point x)) →
      M.BaseSamples I u g L.j Z y →
      (∀ᶠ a in (I : Filter ℕ), Nonempty (M.ImmersedPlot (Z a) (y a) (Order.height (Z a)).toNat)) →
      D.HasDisplacedLie I u g y

/-- Sufficient inputs for an arithmetic closed set with compact
classical points. The last implication is tested at the same scale
and along the same ultrafilter as the local comparison. -/
structure CompactComparisonInputs (A : Set X) : Prop where
  descent : ∀ Z ∈ optima V.data.e (inside A), Chow.DefinedOverAlgebraics M.chow (Z : Set X)
  estimates : ∀ Z : ℕ → Subvariety X, (∀ i, Z i ∈ optima V.data.e (inside A)) →
    (∀ i, i+2 ≤ M.chartCost (Z i)) →
    let u := V.intrinsicScale ∘ Z
    ∃ I : Ultrafilter ℕ, (I : Filter ℕ) ≤ atTop ∧ (∀ x ∈ A, V.SamplingComparison I u Z x) ∧
      (M.HasLowCuts I u Z → Subpower I (M.chartCost ∘ Z) u → Subpower I (V.intrinsicHeight ∘ Z) u)

/-- A stronger local input, independent of the optimal sequence. -/
def HasDisplacedPatches (A : Set X) : Prop :=
  ∀ x ∈ A, ∃ (d : ℕ) (L : M.ImmersedPlot (whole X) x d) (D : V.ArithmeticPatch L),
    ∀ (I : Ultrafilter ℕ) (u : ℕ → ℕ), (I : Filter ℕ) ≤ atTop → Tendsto u (I : Filter ℕ) atTop →
      ∀ h : ℝ, ∃ g : ℝ, h < g ∧ ∀ y : ℕ → X, Tendsto (M.point ∘ y) (I : Filter ℕ) (𝓝 (M.point x)) →
        D.HasDisplacedLie I u g y

variable {A : Set X}

theorem compactComparisonInputs_of_subpower
    (hd : ∀ Z ∈ optima V.data.e (inside A), Chow.DefinedOverAlgebraics M.chow (Z : Set X))
    (hp : V.HasDisplacedPatches A)
    (hh : ∀ (I : Ultrafilter ℕ) (u : ℕ → ℕ) (Z : ℕ → Subvariety X),
      (I : Filter ℕ) ≤ atTop → Tendsto u (I : Filter ℕ) atTop →
      (∀ i, Z i ∈ optima V.data.e (inside A)) → M.HasLowCuts I u Z →
      Subpower I (M.chartCost ∘ Z) u → Subpower I (V.intrinsicHeight ∘ Z) u) :
    V.CompactComparisonInputs A := by
  refine ⟨hd,fun Z hz hc => ?_⟩
  let I : Ultrafilter ℕ := Ultrafilter.of atTop
  have hI : (I : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have hu := V.tendsto_intrinsicScale hI hc
  refine ⟨I,hI,?_,hh I _ Z hI hu hz⟩
  intro x hx h
  obtain ⟨d,L,D,hD⟩ := hp x hx
  obtain ⟨g,hg,hl⟩ := hD I _ hI hu h
  exact ⟨g,hg,d,L,D,fun y hy _ _ => hl y hy⟩

theorem compactComparisonInputs_of_polynomial
    (hd : ∀ Z ∈ optima V.data.e (inside A), Chow.DefinedOverAlgebraics M.chow (Z : Set X))
    (hp : V.HasDisplacedPatches A) {C : ℝ} {N : ℕ}
    (hh : ∀ Z ∈ optima V.data.e (inside A), (V.intrinsicHeight Z : ℝ) ≤ C * (1 + (M.chartCost Z : ℝ))^N) :
    V.CompactComparisonInputs A := by
  apply V.compactComparisonInputs_of_subpower hd hp
  intro I u Z _ hu hz _ hc
  exact hc.of_polynomial_le hu (C := C) (N := N) (.of_forall fun a => hh (Z a) (hz a))

/-- For a finite family only descent remains. In particular the
sequence test cannot serve as independent arithmetic evidence. -/
theorem compactComparisonInputs_of_finite (hf : (optima V.data.e (inside A)).Finite)
    (hd : ∀ Z ∈ optima V.data.e (inside A), Chow.DefinedOverAlgebraics M.chow (Z : Set X)) :
    V.CompactComparisonInputs A := by
  obtain ⟨b,hb⟩ := (hf.image M.chartCost).bddAbove
  refine ⟨hd,fun Z hz hc => ?_⟩
  have h := (hc b).trans (hb (Set.mem_image_of_mem M.chartCost (hz b)))
  omega

end ZilberPink.Coordinates.Variation
