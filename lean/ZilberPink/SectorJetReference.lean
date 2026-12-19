import ZilberPink.SectorJetDefect
import ZilberPink.SectorJetDepth
import ZilberPink.ABMMotion

/-!
# Reference flags supplied by a sector
-/

namespace ZilberPink.Coordinates.Variation

open Filter Precision Separation Tensor MvPolynomial Module
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
    {M : ProjectiveModel X n} (V : Variation M r)


namespace SectorJetData

variable {V} {I : Ultrafilter ℕ} {u : ℕ → ℕ} {g : ℝ} {Z : ℕ → Subvariety X}
    (E : V.SectorJetData I u g Z) (hu : 0 ≤ g ∧ Tendsto u (I : Filter ℕ) atTop)


variable {K : Type} [TopologicalSpace K] {j : ℕ} {x : X}

def InSector (S : HolomorphicSector M x K j) (m : ℕ) : Prop :=
  ∀ᶠ a in (I : Filter ℕ), ∃ (p : K) (z : Vec j) (γ : Path (M.point (E.y a)) (M.point x)),
    S.lift (p,z) = ⟨M.point (E.y a),.mk γ.symm⟩ ∧ (∀ i, 1 ≤ (z i).im) ∧
    1+‖z‖ ≤ (u a:ℝ)^m ∧ (frameValue E.S (E.x a)).det ≠ 0 ∧
    ∀ i, step V.label (frameValue E.S (E.x a)) i = step V.label (V.transportedFrame γ).val i

include hu in
theorem reference_of_sector [CompactSpace K] (hs : M.Smooth) {S : HolomorphicSector M x K j} {m : ℕ}
    (hS : E.InSector S m) (hb : ∀ᶠ a in (I : Filter ℕ), V.bandScale (Z a) ≤ u a) : E.ReferenceBounds := by
  classical
  obtain ⟨d,hd⟩ := V.sector_sample_in_bits hs S m
  let v := fun a => bandBits (u a) * d
  have hv : Subpower I v u := (subpower_bandBits hu.2).mul (subpower_const hu.2 d)
  let T := {H : Mat r // Polarized V.weight V.label (V.Q x) H}
  let P (a : ℕ) (H : T) :=
    pointBasisHeight V.weight V.label H.val ≤ 2^(v a) ∧
      Filtered.rank (parabolicSpace V.label H.val)
        (lieSpace (rational_pointGroup V.weight V.label H.val H.property.basis)) ≤ V.data.a (Z a) ∧
      frameValue E.S (E.x a) ∈ arithmeticFrameClosure
        (orbitFrames V.label (pointGroup V.weight V.label H.val) H.val)
  let H (a : ℕ) : T := if ha : ∃ t, P a t then ha.choose else ⟨_,V.polarized _ _ (V.covers x)⟩
  refine ⟨v,fun _ => V.Q x,fun a => (H a).val,fun a => (H a).property,hv,?_⟩
  filter_upwards [hS,hu.2.eventually hd,E.base.mem,hb] with a ha hd hy hb
  obtain ⟨p,z,γ,hγ,hz,hz',h₀,hf⟩ := ha
  obtain ⟨B,hB,hh,hr,ho⟩ := hd _ _ _ _ _ hγ hz hz' hy.1 hb
  have he : ∃ t, P a t := by
    refine ⟨⟨B,hB⟩,hh,hr.le,?_⟩
    obtain ⟨hdet,T,hT,hf⟩ := mem_orbitFrames_of_step_eq h₀ hf ho
    exact ⟨hdet,fun _ hq => hq _ ⟨hdet,T,realIdentityGroup_subset hT,hf⟩⟩
  change P a (H a)
  rw [show H a = he.choose from dif_pos he]
  exact he.choose_spec

end SectorJetData
end
end ZilberPink.Coordinates.Variation
