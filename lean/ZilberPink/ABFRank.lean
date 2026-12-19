import ZilberPink.ABFComponent
import ZilberPink.ABFTest
import ZilberPink.ABCCompare

/-!
# A mean-order bound on moving centers implies the rank estimate

The measurement may require changing the representative
after choosing the degree and order. Both containment
and the rank are independent of this choice.
-/

namespace ZilberPink.Coordinates.Variation.ArithmeticPatch

open Filter Precision Separation Tensor MvPolynomial
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r d : ℕ} {M : ProjectiveModel X n}
    {V : Variation M r} {x : X} {L : M.ImmersedPlot (whole X) x d} (D : V.ArithmeticPatch L)

local notation "ν" => n+r*r
local notation "π" => FrameTuple.base n r
local notation "b" => L.g ∘ L.q ∘ π

variable {I : Ultrafilter ℕ} {u : ℕ → ℕ} {g : ℝ} {y : ℕ → X} {z : ℕ → Vec (n+r*r)}

/-- The constant must be fixed before the degree and order.
The representative can be selected afterwards. -/
def HasJetBounds (I : Ultrafilter ℕ) (u : ℕ → ℕ) (g : ℝ) (y : ℕ → X) : Prop :=
  ∃ C : ℝ, ∀ l s : ℕ, 0 < l → 0 < s → ∃ z, ∃ P : D.Representative I u g y z,
    ∀ᶠ a in (I : Filter ℕ), Jets.LinearBound C l s (P.jetGroup a) (P.jetMap a)

theorem Representative.rank_of_jetBounds {D : V.ArithmeticPatch L} (P : D.Representative I u g y z)
    (hs : M.Smooth) (hM : M.StableOverAlgebraics)
    (hu : 0 ≤ g ∧ Tendsto u (I : Filter ℕ) atTop)
    (hy : Tendsto (M.point ∘ y) (I : Filter ℕ) (𝓝 (M.point x)))
    (hc : P.Contained) (hj : D.HasJetBounds I u g y) : P.RankBound := by
  obtain ⟨h,hh⟩ := P.exists_constant_dimension hs hM hu hy
  obtain ⟨C,hC⟩ := hj
  obtain ⟨l,s,hl,hs',ht⟩ := Jets.exists_jet_test h C
  obtain ⟨w,Q,hb⟩ := hC l s hl hs'
  have hc' := (P.contained_iff Q hs hM hu hy).mp hc
  apply (P.rankBound_iff Q hM hu hy).mpr
  filter_upwards [hh,P.component_eq Q hM hu hy,Q.jetGroup_dimension hs hM hu hy,Q.jetMap_mem hc',
    Q.chart_rank hM hu hy,hb] with a hh he hdim hm hr hb
  rw [he] at hh
  obtain ⟨hG,hG'⟩ := hdim
  rw [hh,← hr.2.1]
  exact ht hG (hG'.trans hh) _ hm hr.1 hr.2.2 hb

theorem hasResidueRank_of_jets (hs : M.Smooth) (hM : M.StableOverAlgebraics)
    (hu : 0 ≤ g ∧ Tendsto u (I : Filter ℕ) atTop) (hh : V.HasIntrinsicEstimate Set.univ)
    (hf : D.HasSmallSections I u g)
    (hj : ∀ y, Tendsto (M.point ∘ y) (I : Filter ℕ) (𝓝 (M.point x)) → D.HasJetBounds I u g y) :
    D.HasResidueRank I u g := by
  intro y hy z P
  have he := D.lowDetectorSection_of_small hs hM hu hy P.close P.gap P.N P.B hh hf
  exact P.rank_of_jetBounds hs hM hu hy
    (D.containment_of_lowSection hM hu hy P.close P.gap P.N P.B he) (hj y hy)

end
end ZilberPink.Coordinates.Variation.ArithmeticPatch
