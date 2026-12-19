import ZilberPink.ABHGrowth
import ZilberPink.ABHOptima
import ZilberPink.AAWSamples

/-!
# Interior samples for arithmetic relative optima

Precision and intrinsic height control imply finiteness and
descent if every putative sequence has separated base
samples approaching one point of the base. Compactness of
the arithmetic input alone is sufficient for this step.
-/

namespace ZilberPink.Coordinates.Variation

open Filter Set
open scoped Topology

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) (A : Set X)

/-- Rule out escape to the boundary of all sufficiently separated
base samples. The exponent and ultrafilter can be chosen after
the sequence of relative optima. -/
def ArithmeticSamplesStayInside : Prop :=
  ∀ Z : ℕ → Subvariety X, (∀ a, Z a ∈ optima V.data.e (M.arithmeticInside A)) →
    (∀ a, a + 2 ≤ M.chartCost (Z a)) →
    ∃ I : Ultrafilter ℕ, (I : Filter ℕ) ≤ atTop ∧ ∃ (c : ℕ) (b : ℕ → X) (x : X),
      x ∈ A ∧ Tendsto (M.point ∘ b) (I : Filter ℕ) (𝓝 (M.point x)) ∧
      ∀ j, M.rep x j ≠ 0 → M.BaseSamples I (V.intrinsicScale ∘ Z) c j Z b

variable {A}

theorem arithmeticSamplesStayInside_of_compact (hM : M.StableOverAlgebraics)
    (hk : IsCompact (M.value ⁻¹' A)) : V.ArithmeticSamplesStayInside A := by
  intro Z hz hc
  let I : Ultrafilter ℕ := Ultrafilter.of atTop
  have hI : (I : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  refine ⟨I,hI,hM.exists_samples_in_compact hk (V.tendsto_intrinsicScale hI hc) ?_ ?_⟩
  · exact .of_forall fun a => (M.chartCost_le_iff (hz a).1.2 _).mp (V.chartCost_le_intrinsicScale _)
  · exact .of_forall fun a => (hz a).1.1

theorem arithmeticSamplesStayInside_of_finite (hf : (optima V.data.e (M.arithmeticInside A)).Finite) :
    V.ArithmeticSamplesStayInside A := by
  obtain ⟨b,hb⟩ := (hf.image M.chartCost).bddAbove
  intro Z hz hc
  have h := (hc b).trans (hb (mem_image_of_mem _ (hz b)))
  omega

variable {V} (hp : V.HasDisplacedPatches A) (hs : M.Smooth) (hM : M.StableOverAlgebraics)
    (hA : Chow.DefinedOverAlgebraics M.chow A) (hh : V.HasIntrinsicEstimate A)
include hp hs hM hA hh

theorem HasDisplacedPatches.finite_arithmetic_of_interior (hn : V.ArithmeticSamplesStayInside A) :
    (optima V.data.e (M.arithmeticInside A)).Finite := by
  apply V.arithmetic_finite_of_affine_growth hM hA hh
  intro Z hz hc
  obtain ⟨I,hI,c,b,x,hx,ht,hb⟩ := hn Z hz hc
  exact ⟨I,hI,hp.affineWithinPower hs hM hI hc hx ht hb⟩

theorem HasDisplacedPatches.interior_iff_finite_descent :
    V.ArithmeticSamplesStayInside A ↔ (optima V.data.e (inside A)).Finite ∧
      ∀ Z ∈ optima V.data.e (inside A), Chow.DefinedOverAlgebraics M.chow (Z : Set X) := by
  rw [← hp.arithmetic_finite_iff hs hM hA]
  exact ⟨hp.finite_arithmetic_of_interior hs hM hA hh,V.arithmeticSamplesStayInside_of_finite⟩

theorem HasDisplacedPatches.finite_descent_of_compact_input (hk : IsCompact (M.value ⁻¹' A)) :
    (optima V.data.e (inside A)).Finite ∧
      ∀ Z ∈ optima V.data.e (inside A), Chow.DefinedOverAlgebraics M.chow (Z : Set X) :=
  (hp.interior_iff_finite_descent hs hM hA hh).mp (V.arithmeticSamplesStayInside_of_compact hM hk)

end ZilberPink.Coordinates.Variation
