import ZilberPink.CurveJetSingleton
import ZilberPink.SingletonDescent

/-!
# Descent of numerical points from mean orders on a curve

The sequence of period points is constant. No height bound
for varying Hodge classes is needed.
-/

namespace ZilberPink.Coordinates.Variation

open Filter Set Precision
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    {V : Variation M r} (hs : M.Smooth) (hM : M.StableOverAlgebraics) (hd : sdim (whole X) ≤ 1)

include hs hM hd in
theorem HasPointJetBounds.defined_point (h : V.HasPointJetBounds)
    {x : X} (hx : V.pointOrbitRank x + 2 ≤ V.data.a (whole X)) :
    Chow.DefinedOverAlgebraics M.chow {x} := by
  obtain ⟨d,L,D,hD⟩ := h x
  have hj : M.rep x L.j ≠ 0 := by simpa only [L.center] using L.chart.self_of_nhds
  apply hM.defined_of_singletons hj
  intro I hI k
  have hu : Tendsto id (I : Filter ℕ) atTop := tendsto_id.mono_left hI
  let y := fun _ : ℕ => x
  have hy : Tendsto (M.point ∘ y) (I : Filter ℕ) (𝓝 (M.point x)) := tendsto_const_nhds
  obtain ⟨g,hg,hj⟩ := hD I id hI hu y hy (fun _ => hx) k
  obtain ⟨b,B,hb,he,_,hc⟩ := hj.singleton_locus hs hM hd ⟨(Nat.cast_nonneg _).trans hg,hu⟩ hy
    (.of_forall fun _ => hx) (fun C => hu.eventually (eventually_ge_atTop (C * V.intrinsicHeight (M.pointsOf y 0))))
  exact ⟨g,b,B,hg,hb,he,hc⟩

include hs hM hd in
theorem HasPointJetBounds.defined_numerical (h : V.HasPointJetBounds)
    {Z : Subvariety X} (hz : Z ∈ V.data.numerical) : Chow.DefinedOverAlgebraics M.chow (Z : Set X) := by
  obtain ⟨x,he,hx⟩ := (V.numerical_curve_iff hd (hs.2.analyticCover M.classicallyConnected)).mp hz
  rw [he]
  exact h.defined_point hs hM hd hx

end
end ZilberPink.Coordinates.Variation
