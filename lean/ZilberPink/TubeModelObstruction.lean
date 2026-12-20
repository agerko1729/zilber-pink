import ZilberPink.TubeModelApproach
import ZilberPink.TubeModelConclusion

/-!
# Failure of realization forces the local marked locus into the exceptional images
-/

namespace ZilberPink.Energy.Characters

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates PathCover Fuchsian Fuchsian.Infinitesimal

namespace Family

variable {B : Type} [TopologicalSpace B] {q r : ℕ} (D : Family B q) {x y : B}

open TubeModel Configuration Equations.Filtered Equations.Filtered.Exceptional
namespace VerticalLift
variable {T : ModelObj} {ht : T.M.StableOverAlgebraics} {v : Fin q → RelativeLine.Site ht}
    {F : Family T.M.Points q} {y : T.M.Points} {V : Variation (AffineLine.model (F.X y).P) r}
    {E : V.MonodromySplit (AffineLine.smooth _) (ClosedFamily.mark (F.X y).w)}
    (L : F.VerticalLift y V E) (h : Presents v F)
    {j : Fin T.n} {s : Fin q → Fin T.n} (hj : ∀ z, T.M.rep z j ≠ 0)
    (hp : ∀ z, deleted s (T.M.chart j z) = (F.X (T.M.point z)).P)

open Equations
variable (hm : F.stationary) (hx : F.arithmeticMark) {S : Set (F.Loop y)} (hs : S.Finite) (hg : Generates S)
    {u : Vec T.n} (hu : T.M.chart j (T.M.value y) = u)

include h hj hp hm hx hs hg hu

/-- Absence of a global moving realization forces a small germ even if
one tests all nearby realizations with the central set of loop matrices. -/
theorem small_of_no_realization (hn : ¬ Nonempty (V.MovingLoopRealization (AffineLine.smooth _))) :
    ∃ O ∈ 𝓝 u, LowerDimension.Small (Order.height (whole T.X)).toNat
      (markedLocus E.moving.variation (F.X y).w S s u O) := by
  have he : ¬ ∃ᶠ b in 𝓝 u, b ∈ markedLocus E.moving.variation (F.X y).w S s u univ ∧
      b ∉ lowTuples T.n (Order.height (whole T.X)).toNat := by
    intro hf
    have m := persistent_of_locus (ht := ht) hj hp hm hx hs hg hu hf
    exact hn ⟨(m.realization h hj hp).choose⟩
  have hf := not_frequently.mp he
  refine ⟨_,hf,(small_lowTuples _).subset ?_⟩
  intro b hb
  by_contra hc
  exact hb.1 ⟨⟨mem_univ _,hb.2⟩,hc⟩

theorem small_of_missing_match (hw : V.weight = 0) {z : AffineLine.Space (F.X y).P}
    (hv : V.FullMonodromyLie (AffineLine.smooth _) z)
    (hn : WeightedVariation.arithmeticFullMatches (A := ClosedFamily.plane (F.X y).P) ⟨r,V,hw⟩ ≠ univ) :
    ∃ O ∈ 𝓝 u, LowerDimension.Small (Order.height (whole T.X)).toNat
      (markedLocus E.moving.variation (F.X y).w S s u O) := by
  apply small_of_no_realization h hj hp hm hx hs hg hu
  rintro ⟨R⟩
  exact hn (WeightedVariation.arithmeticFullMatches_of_loopRealization (A := ClosedFamily.plane _)
    ⟨r,V,hw⟩ hv R)

end VerticalLift

end Family
end
end ZilberPink.Energy.Characters
