import ZilberPink.ABJMean
import ZilberPink.ABFRank

/-!
# The rank and jet hypotheses have the same strength

Under containment, rank controls all polynomial degrees
and all jet orders simultaneously on a single
representative, with constant independent of its marking.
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

namespace Representative

variable {D} (P : D.Representative I u g y z)

theorem uniform_of_rank (hs : M.Smooth) (hM : M.StableOverAlgebraics)
    (hu : 0 ≤ g ∧ Tendsto u (I : Filter ℕ) atTop)
    (hy : Tendsto (M.point ∘ y) (I : Filter ℕ) (𝓝 (M.point x)))
    (hc : P.Contained) (hr : P.RankBound) :
    ∀ᶠ a in (I : Filter ℕ), ∀ l s, Jets.LinearBound (Jets.pathDegree V.weight V.label (r*r)) l s
      (P.jetGroup a) (P.jetMap a) := by
  have ht := D.parameter_zero ▸ D.parameter_analytic.continuousAt.tendsto.comp (P.limit hu hy)
  have hp := D.residue_baseSamples hM hu hy P.close P.gap P.N
  filter_upwards [P.B.immersedPlot hp hu.2 hM,ht.eventually D.eventually_shift,
    P.jetMap_mem hc,P.chart_rank hM hu hy,hr] with a hP hi hm hφ hr l s
  obtain ⟨B⟩ := hP
  obtain ⟨t,_,ht,hG,_,hd,_⟩ := V.germGroup_maximal hs B.toLocalPlot hi.mem
  change P.jetGroup a = pointGroup V.weight V.label (V.H D.i t) at hG
  rw [hG] at hm ⊢
  apply Jets.linearBound_of_rank (V.polarized _ _ ht).basis hm hφ.1
  exact ((V.chart_finrank ht).symm.trans hd).le.trans (hr.trans_eq hφ.2.1.symm)

theorem rankBound_iff_jetBounds (hs : M.Smooth) (hM : M.StableOverAlgebraics)
    (hu : 0 ≤ g ∧ Tendsto u (I : Filter ℕ) atTop)
    (hy : Tendsto (M.point ∘ y) (I : Filter ℕ) (𝓝 (M.point x)))
    (hc : P.Contained) : P.RankBound ↔ D.HasJetBounds I u g y := by
  refine ⟨fun hr => ?_,P.rank_of_jetBounds hs hM hu hy hc⟩
  exact ⟨_,fun l s _ _ => ⟨z,P,(P.uniform_of_rank hs hM hu hy hc hr).mono fun _ h => h l s⟩⟩

theorem jetBounds_iff_displacedLie (hs : M.Smooth) (hM : M.StableOverAlgebraics)
    (hu : 0 ≤ g ∧ Tendsto u (I : Filter ℕ) atTop)
    (hy : Tendsto (M.point ∘ y) (I : Filter ℕ) (𝓝 (M.point x)))
    (hc : P.Contained) : D.HasJetBounds I u g y ↔ D.HasDisplacedLie I u g y :=
  (P.rankBound_iff_jetBounds hs hM hu hy hc).symm.trans (P.rankBound_iff_displacedLie hs hM hu hy hc)

end Representative

end
end ZilberPink.Coordinates.Variation.ArithmeticPatch
