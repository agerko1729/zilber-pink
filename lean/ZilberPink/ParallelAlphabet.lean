import ZilberPink.ParallelTransport
import ZilberPink.ParallelGenerators
import ZilberPink.AALArithmeticCurve

/-!
# Uniform generation on the inverse images of the parallel lines
-/

namespace ZilberPink.Coordinates.ProjectiveModel.CoverProjection

open Set Filter PrimeChart PathCover Function Topology
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] {n d : ℕ} {M : ProjectiveModel X n}
    (F : M.CoverProjection (d+1)) (A : ParallelSlices F.p)

theorem parallel_alphabet : ∃ k, ∀ (a : A.offsets) (z : (F.model (A.line a)).Points),
    ∃ S : Set (FundamentalGroup _ z), S.Finite ∧ Submonoid.closure S = ⊤ ∧ S.ncard ≤ k := by
  let b := A.offsets_nonempty.to_subtype.some
  let w := (A.line b).inc (A.line b).w
  obtain ⟨t,ht⟩ := A.exists_plane_rank
  refine ⟨2 * ((F.proj ⁻¹' {w}).ncard * t),fun a z => ?_⟩
  let L := A.line a
  let u := F.down L z
  haveI := A.plane_fg a u
  obtain ⟨S,hS,he,hn⟩ := alphabet_of_finite_cover (F.down_cover L) z (F.down_finite L u)
  have h : ((F.down L) ⁻¹' {u}).ncard ≤ (F.proj ⁻¹' {L.inc u}).ncard := by
    rw [← (F.embedding L).injective.injOn.ncard_image]
    apply ncard_le_ncard _ (F.finite _)
    rintro _ ⟨v,hv,rfl⟩
    exact (F.square L v).trans (congrArg L.inc hv)
  haveI : PathConnectedSpace {u : Vec (d+1) // MvPolynomial.eval u F.p ≠ 0} :=
    isPathConnected_iff_pathConnectedSpace.mp (pathConnected_polynomial w.property)
  let γ := Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath (L.inc u) w)
  have hc : (F.proj ⁻¹' {L.inc u}).ncard = (F.proj ⁻¹' {w}).ncard :=
    Nat.card_congr (Equiv.ofBijective _ (F.cover.monodromy_bijective γ))
  exact ⟨S,hS,he,hn.trans (Nat.mul_le_mul_left 2 (Nat.mul_le_mul (h.trans_eq hc) (ht a u).le))⟩

end
end ZilberPink.Coordinates.ProjectiveModel.CoverProjection
