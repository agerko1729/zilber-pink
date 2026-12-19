import ZilberPink.YRRatios
import ZilberPink.YRSquare

/-!
# Uniqueness of the varying map for the Betti square

Two flat identifications have the same images of the upper
flags locally. Their reference maps take each projected seed
to the same vector. These conditions force their maps of the
varying square to agree.
-/

namespace ZilberPink.PairedFlags.SuspensionBlock

open Coordinates Filter Set
open scoped Topology

variable {s : ℕ} {U : Submodule ℂ (Vec s)} {b : Vec s}
    (G : SuspensionBlock s U b)

structure IsoPair (D₁ D₂ B₁ B₂ : Vec s ≃ₗ[ℂ] Vec s) where
  upper : Vec G.m →ₗ[ℂ] Vec G.k
  inclusion : Vec G.l →ₗ[ℂ] Vec G.k
  pair : Vec G.l →ₗ[ℂ] Vec s × Vec s
  first : G.diagram.Iso upper inclusion pair D₁ B₁
  second : G.diagram.Iso upper inclusion pair D₂ B₂
  flags : ∃ x, ∀ᶠ t in 𝓝 x, ∀ p,
    first.top '' step G.parameter.label (G.parameter.frame t) p =
    second.top '' step G.parameter.label (G.parameter.frame t) p

variable {G} {D₁ D₂ B₁ B₂ : Vec s ≃ₗ[ℂ] Vec s} (A : G.IsoPair D₁ D₂ B₁ B₂)

theorem IsoPair.ratio_preserves : ∃ x, G.parameter.Preserves (A.first.ratio A.second).top x := by
  obtain ⟨x,hx⟩ := A.flags
  refine ⟨x,hx.mono fun y hy p v hv => ?_⟩
  rw [LinearMap.toMatrix'_mulVec]
  change A.second.top.symm (A.first.top v) ∈ step G.parameter.label (G.parameter.frame y) p
  have h : A.first.top v ∈ A.second.top '' step G.parameter.label (G.parameter.frame y) p := by
    rw [← hy]
    exact ⟨v,hv,rfl⟩
  obtain ⟨w,hw,he⟩ := h
  rwa [← he, A.second.top.symm_apply_apply]

include A in
theorem IsoPair.agree (hb : b ≠ 0) (he : B₁ b = B₂ b) {v : Vec s} (hv : v ∈ U) : D₁ v = D₂ v := by
  obtain ⟨x,hx⟩ := A.ratio_preserves
  have h₀ : (B₁.trans B₂.symm).toLinearMap b = b := by
    change B₂.symm (B₁ b) = b
    rw [he, B₂.symm_apply_apply]
  have h := G.fixes (A.first.ratio A.second) hx hb h₀ hv
  exact D₂.symm_apply_eq.mp h

end ZilberPink.PairedFlags.SuspensionBlock

namespace ZilberPink.Coordinates.Variation.SquareSpan

open Set PairedFlags

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
    {M : ProjectiveModel X n} {V : Variation M r} {z : X} {hs : M.Smooth}
    (B : V.SquareSpan z hs)

theorem paired_flag_uniqueness {I : Type*} (P : I → Module.End ℂ (Vec B.s))
    (hspan : (⨆ i, (P i).range) = ⊤) (hp : ∀ i, B.CommutesLoops (P i))
    (C : ∀ i, P i ≠ 0 → SuspensionBlock B.s (P i).range (P i B.seed))
    {D₁ D₂ B₁ B₂ : Vec B.s ≃ₗ[ℂ] Vec B.s} (h₀ : B₁ B.seed = B₂ B.seed)
    (hcoeff : ∀ i, ∃ Q : Module.End ℂ (Vec B.s),
      (∀ v, B₁ (P i v) = Q (B₁ v)) ∧ (∀ v, B₂ (P i v) = Q (B₂ v)))
    (A : ∀ i h, (C i h).IsoPair D₁ D₂ B₁ B₂) : D₁ = D₂ := by
  have hi : (⨆ i, (P i).range) ≤ (D₁.toLinearMap - D₂.toLinearMap).ker := by
    refine iSup_le fun i => ?_
    by_cases he : P i = 0
    · rw [he, LinearMap.range_zero]
      exact bot_le
    obtain ⟨Q,h₁,h₂⟩ := hcoeff i
    have h : B₁ (P i B.seed) = B₂ (P i B.seed) := by rw [h₁,h₂,h₀]
    intro v hv
    change D₁ v - D₂ v = 0
    exact sub_eq_zero.mpr ((A i he).agree (B.nonzero_seed_component (hp i) he) h hv)
  rw [hspan] at hi
  apply LinearEquiv.ext
  intro v
  exact sub_eq_zero.mp (hi (Submodule.mem_top : v ∈ ⊤))

end ZilberPink.Coordinates.Variation.SquareSpan
