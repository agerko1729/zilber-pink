import ZilberPink.ACBPieces
import ZilberPink.ACBCluster

/-!
# The unique limit in a flat marking

Uniform bounds give compactness of the tuple of Hodge
projections. One cluster simultaneously maximizes every
Hodge mass on complex vectors. Vanishing of a mass
detects the kernel of its projection. Comparison of
the kernels forces equality of all cluster points.
-/

namespace ZilberPink.Coordinates.PuncturedLine

open Matrix Filter Set Metric FixedPart
open scoped Topology Matrix.Norms.Elementwise

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ} {H : ℂ → Mat r}

theorem HorizontalDisk.exists_limit (h : HorizontalDisk w a Q H) :
    ∃ P, Splits w a Q P ∧ Tendsto (fun z => parts a (H z)) (𝓝[≠] (0 : ℂ)) (𝓝 P) := by
  let f := fun z => parts a (H z)
  obtain ⟨C,hC⟩ := h.parts_bound
  let K := {T : ℤ → Mat r | ∀ p, T p ∈ closedBall 0 C}
  have hk : IsCompact K := isCompact_pi_infinite fun _ => isCompact_closedBall _ _
  have hf : ∀ᶠ z in 𝓝[≠] (0 : ℂ), f z ∈ K := hC.mono fun z hz p => by simpa using hz p
  let u := fun t : ℤ × Vec r => componentMass w Q t.1 t.2
  have hu (t) : Continuous (u t) := continuous_componentMass ..
  have hm (t) : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ContinuousAt (u t ∘ f) z ∧ MaximumGerm (u t ∘ f) z := by
    have he : u t ∘ f = fun z => mass w a Q (H z) t.2 t.1 := funext fun z => componentMass_parts ..
    rw [he]
    exact h.near.mono fun _ hz => disk_mass hz _ _
  obtain ⟨P,hP,he⟩ := exists_simultaneous_max hk hf u hu hm
  have ht : ∀ᶠ z in 𝓝[≠] (0 : ℂ), Splits w a Q (f z) := h.mono fun _ hz => splits_parts hz.1
  have hs := Splits.of_cluster ht hP
  refine ⟨P,hs,hk.tendsto_nhds_of_unique_mapClusterPt hf ?_⟩
  intro T _ hT
  exact (Splits.of_cluster ht hT).eq_of_le hs (fun p v => he T hT (p,v))

end ZilberPink.Coordinates.PuncturedLine
