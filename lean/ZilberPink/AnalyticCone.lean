import ZilberPink.Base
import ZilberPink.ComplexGerms

/-!
# Analytic cones away from the vertex

The cone contains its vertex. Local equations are required at
every other point of the ambient complex vector space.
-/

namespace ZilberPink.Coordinates

open Filter Set
open scoped Topology

structure AnalyticCone {n : ℕ} (S : Set (Vec n)) : Prop where
  zero_mem : 0 ∈ S
  smul_mem : ∀ v ∈ S, ∀ c : ℂ, c • v ∈ S
  equations : ∀ x : Vec n, x ≠ 0 → ComplexGerms.ZerosAt S x

theorem AnalyticCone.isClosed {n : ℕ} {S : Set (Vec n)} (h : AnalyticCone S) : IsClosed S := by
  apply isOpen_compl_iff.mp
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  obtain ⟨F, ha, he⟩ := h.equations x (fun hh => hx (hh.symm ▸ h.zero_mem))
  have hn := he.self_of_nhds.not.mp hx
  push Not at hn
  obtain ⟨f, hf, hn⟩ := hn
  filter_upwards [he, (ha f hf).continuousAt.eventually_ne hn] with y hy hne hy'
  exact hne (hy.mp hy' f hf)

end ZilberPink.Coordinates
