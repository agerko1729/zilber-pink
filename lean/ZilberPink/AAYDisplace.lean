import ZilberPink.AAYGraph
import ZilberPink.AAYContain
import ZilberPink.ABEGerm

/-!
# Comparison on one affine representative

Continuation along the smooth implicit sheets identifies
the germ groups and transfers torsor containment. Neither
comparison test needs to be repeated on the horizontal graph.
-/

namespace ZilberPink.Coordinates.Variation.ArithmeticPatch

open Filter Precision Separation Tensor MvPolynomial
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r d : ℕ} {M : ProjectiveModel X n}
    {V : Variation M r} {x : X} {L : M.ImmersedPlot (whole X) x d} (D : V.ArithmeticPatch L)

local notation "ν" => n+r*r
local notation "π" => FrameTuple.base n r
local notation "b" => L.g ∘ L.q ∘ π

open scoped Matrix.Norms.Frobenius

variable {I : Ultrafilter ℕ} {u : ℕ → ℕ} {g : ℝ} {y : ℕ → X} {z : ℕ → Vec (n+r*r)}

namespace Representative

variable {D} {w : ℕ → Vec (n+r*r)} (P : D.Representative I u g y z) (T : D.Representative I u g y w)
    (hs : M.Smooth) (hM : M.StableOverAlgebraics) (hu : 0 ≤ g ∧ Tendsto u (I : Filter ℕ) atTop)
    (hy : Tendsto (M.point ∘ y) (I : Filter ℕ) (𝓝 (M.point x)))

include hs hM hu hy in
theorem contained_iff : P.Contained ↔ T.Contained :=
  ⟨fun h => P.contained_of_eq T hs hM hu hy h (P.germGroup_eq T hM hu hy),
   fun h => T.contained_of_eq P hs hM hu hy h (T.germGroup_eq P hM hu hy)⟩

include hs hM hu hy in
theorem hasDisplacedLie (hr : P.RankBound) (hc : P.Contained) : D.HasDisplacedLie I u g y := by
  obtain ⟨v,⟨Q⟩⟩ := P.exists_on_graph hs hM hu hy hr hc
  exact Q.on_graph hs hM hu hy ((P.rankBound_iff Q hM hu hy).mp hr) ((P.contained_iff Q hs hM hu hy).mp hc)

include hs hM hu hy in
theorem hasDisplacedLie_of_lowTorsor (hr : P.RankBound) (hc : D.LowTorsor I u z P.B.Y) :
    D.HasDisplacedLie I u g y :=
  P.hasDisplacedLie hs hM hu hy hr (P.contained_of_lowTorsor hM hu hy hc)

include hs hM hu hy in
theorem rankBound_of_lie (h : ∀ᶠ a in (I : Filter ℕ), lie (V.germGroup (P.B.Y a) D.i (b (z a))) ⊆
      ((PrimeChart.zariskiTangent (P.N.prime a) (z a)).map (derivativeAt D.marking (z a)) : Set (Mat r))) :
    P.RankBound := by
  have ht := D.parameter_zero ▸ D.parameter_analytic.continuousAt.tendsto.comp (P.limit hu hy)
  have hp := D.residue_baseSamples hM hu hy P.close P.gap P.N
  filter_upwards [P.B.immersedPlot hp hu.2 hM,ht.eventually D.eventually_shift,h] with a hP hi h
  obtain ⟨B⟩ := hP
  obtain ⟨t,_,ht,hG,_,hd,_⟩ := V.germGroup_maximal hs B.toLocalPlot hi.mem
  change V.germGroup (P.B.Y a) D.i (b (z a)) = V.markedGroup D.i t at hG
  rw [hG] at h
  exact (hd.symm.trans (V.chart_finrank ht)).le.trans (Submodule.finrank_mono (show V.chartLieSpace ht ≤ _ from h))

include hs hM hu hy in
theorem rankBound_of_displacedLie (h : D.HasDisplacedLie I u g y) : P.RankBound := by
  obtain ⟨v,h⟩ := h
  have he : b ∘ (D.lift ∘ v) = L.g ∘ L.q ∘ v :=
    funext fun _ => congrArg (L.g ∘ L.q) (FrameTuple.base_pack _ _)
  dsimp only at h
  rw [← he] at h
  obtain ⟨_,hc,hg,N,B,hl⟩ := h
  let Q : D.Representative I u g y (D.lift ∘ v) := ⟨hc,hg,N,B⟩
  exact (P.rankBound_iff Q hM hu hy).mpr (Q.rankBound_of_lie hs hM hu hy hl)

include hs hM hu hy in
theorem rankBound_iff_displacedLie (hc : P.Contained) : P.RankBound ↔ D.HasDisplacedLie I u g y :=
  ⟨fun hr => P.hasDisplacedLie hs hM hu hy hr hc,P.rankBound_of_displacedLie hs hM hu hy⟩

end Representative

theorem hasDisplacedLie_of_rank (hs : M.Smooth) (hM : M.StableOverAlgebraics)
    (hu : 0 ≤ g ∧ Tendsto u (I : Filter ℕ) atTop) (hy : Tendsto (M.point ∘ y) (I : Filter ℕ) (𝓝 (M.point x)))
    (hr : ∀ z (P : D.Representative I u g y z), P.RankBound ∧ D.LowTorsor I u z P.B.Y) :
    D.HasDisplacedLie I u g y := by
  obtain ⟨z,⟨P⟩⟩ := D.exists_representative hM hu hy
  exact P.hasDisplacedLie_of_lowTorsor hs hM hu hy (hr z P).1 (hr z P).2


end
end ZilberPink.Coordinates.Variation.ArithmeticPatch
