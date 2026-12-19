import ZilberPink.SectorJetData
import ZilberPink.ABEMatrix

/-!
# Horizontal equations and the rank of a varying comparison germ

Identification of the kernel at the center, together
with annihilation of horizontal vectors nearby, suffices.
The exceptional set of indices depends on the polynomial
system but is independent of the comparison germ.
-/

namespace ZilberPink.Coordinates.Variation

open Filter Precision Separation Tensor MvPolynomial Module
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
    {M : ProjectiveModel X n} (V : Variation M r)

namespace SectorJetData

variable {V} {I : Ultrafilter ℕ} {u : ℕ → ℕ} {g : ℝ} {Z : ℕ → Subvariety X}
    (E : V.SectorJetData I u g Z) (hu : 0 ≤ g ∧ Tendsto u (I : Filter ℕ) atTop)

def localRows (a : ℕ) (t : Vec (Locus.dimension E.N.s)) :=
  ((E.A a).map (eval ((E.N.chart a).c t))).mulVecLin.comp (fderiv ℂ (E.N.chart a).c t).toLinearMap

omit [IrreducibleSpace X] in
theorem localRows_zero (a : ℕ) : E.localRows a 0 = E.horizontalRows a := by
  unfold localRows
  rw [(E.N.chart a).center]
  rfl

omit [IrreducibleSpace X] in
theorem comparison_rank (hu : Tendsto u (I : Filter ℕ) atTop) :
    ∀ᶠ a in (I : Filter ℕ), ∀ φ : Vec (Locus.dimension E.N.s) → Mat r,
      (fderiv ℂ φ 0).toLinearMap.ker ≤ (E.horizontalRows a).ker →
      (∀ᶠ t in 𝓝 0, (E.localRows a t).ker ≤ (fderiv ℂ φ t).toLinearMap.ker) →
      (∀ᶠ t in 𝓝 0, finrank ℂ (fderiv ℂ φ t).toLinearMap.range ≤ finrank ℂ (fderiv ℂ φ 0).toLinearMap.range) ∧
        (∀ v, E.horizontalRows a v = 0 → fderiv ℂ φ 0 v = 0) := by
  filter_upwards [E.N.rank_on_chart hu E.low] with a hr φ hc ht
  rw [← E.localRows_zero a] at hc ⊢
  refine ⟨?_,fun _ h => ht.self_of_nhds h⟩
  filter_upwards [hr,ht] with t hr ht
  change finrank ℂ (E.localRows a t).range = finrank ℂ (E.localRows a 0).range at hr
  have h₁ := (E.localRows a t).finrank_range_add_finrank_ker
  have h₂ := (E.localRows a 0).finrank_range_add_finrank_ker
  have h₃ := (fderiv ℂ φ t).toLinearMap.finrank_range_add_finrank_ker
  have h₄ := (fderiv ℂ φ 0).toLinearMap.finrank_range_add_finrank_ker
  have h₅ := Submodule.finrank_mono hc
  have h₆ := Submodule.finrank_mono ht
  omega

end SectorJetData
end
end ZilberPink.Coordinates.Variation
