import ZilberPink.AAYCompare
import ZilberPink.ABEBase
import ZilberPink.ABEDetector

/-!
# Independence of the marked generic group from the gap representative
-/

namespace ZilberPink.Coordinates.Variation.ArithmeticPatch.Representative

open Filter Precision
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r d : ℕ} {M : ProjectiveModel X n}
    {V : Variation M r} {x : X} {L : M.ImmersedPlot (whole X) x d} {D : V.ArithmeticPatch L}
    {I : Ultrafilter ℕ} {u : ℕ → ℕ} {g : ℝ} {y : ℕ → X} {z w : ℕ → Vec (n+r*r)}
    (P : D.Representative I u g y z) (T : D.Representative I u g y w)
    (hM : M.StableOverAlgebraics) (hu : 0 ≤ g ∧ Tendsto u (I : Filter ℕ) atTop)
    (hy : Tendsto (M.point ∘ y) (I : Filter ℕ) (𝓝 (M.point x)))

local notation "π" => FrameTuple.base n r
local notation "b" => L.g ∘ L.q ∘ π

include P hM hu hy in
theorem limit_base : Tendsto (M.chart L.j ∘ (b ∘ z)) (I : Filter ℕ) (𝓝 (M.chart L.j x)) := by
  have h := (FrameTuple.analytic_base n r (D.graph x)).continuousAt.tendsto.comp (P.limit hu hy)
  have he : π (D.graph x) = M.chart L.j x := FrameTuple.base_pack _ _
  rw [he] at h
  exact h.congr' ((P.chart hM hu hy).mono fun _ h => h.symm)

include hM hu hy in
private theorem germGroup_le :
    ∀ᶠ a in (I : Filter ℕ), V.germGroup (T.B.Y a) D.i (b (w a)) ⊆ V.germGroup (P.B.Y a) D.i (b (z a)) := by
  obtain ⟨U,hU,H⟩ := D.exists_detectorDomain
  have hp := D.residue_baseSamples hM hu hy P.close P.gap P.N
  have ht := D.residue_baseSamples hM hu hy T.close T.gap T.N
  have hP := P.limit_base hM hu hy
  have hT := T.limit_base hM hu hy
  have he := P.B.analytic_transfer hp hu hM hP (ht.mem.mono fun _ h => h.2) (P.close_base T hM hu hy) hU
  filter_upwards [hp.mem,ht.mem,hP.eventually hU,hT.eventually hU,he,P.B.immersedPlot hp hu.2 hM,
    P.component_eq T hM hu hy] with a hp ht hP hT he hB hY
  rw [← hY]
  obtain ⟨B⟩ := hB
  exact H.transfer B.toLocalPlot hp.2 ht.2 hP hT he

include hM hu hy in
theorem germGroup_eq :
    ∀ᶠ a in (I : Filter ℕ), V.germGroup (P.B.Y a) D.i (b (z a)) = V.germGroup (T.B.Y a) D.i (b (w a)) := by
  filter_upwards [P.germGroup_le T hM hu hy,T.germGroup_le P hM hu hy] with a h h'
  exact Set.Subset.antisymm h' h

end
end ZilberPink.Coordinates.Variation.ArithmeticPatch.Representative
