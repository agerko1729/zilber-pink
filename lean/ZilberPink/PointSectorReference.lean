import ZilberPink.PointSheetHeight
import ZilberPink.PointSectorDepth
import ZilberPink.PointSectorFlag
import ZilberPink.SectorJetReference

/-!
# Arithmetic reference points in a sector

The sector realizes the nearby flag up to equality of
filtrations. Its point belongs to the original optimal
member and has chart cost polynomial in the scale.
There is no genericity requirement on that point.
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


def NearArithmeticSector : Prop :=
  ∃ (x : X) (K : Type) (_ : TopologicalSpace K) (_ : CompactSpace K) (j : ℕ)
    (S : HolomorphicSector M x K j) (m N : ℕ) (y : ℕ → X) (R : ℕ → Mat r),
    (∀ i j, Negligible I u g (fun a => frameValue E.S (E.x a) i j - R a i j)) ∧
    ∀ᶠ a in (I : Filter ℕ), y a ∈ (Z a : Set X) ∧ M.pointsOf y a ∈ M.chartBounded (u a^N) ∧
      ∃ (p : K) (z : Vec j) (γ : Path (M.point (y a)) (M.point x)),
        S.lift (p,z) = ⟨M.point (y a),.mk γ.symm⟩ ∧ (∀ i, 1 ≤ (z i).im) ∧
        1+‖z‖ ≤ (u a:ℝ)^m ∧ (R a).det ≠ 0 ∧ ∀ i, step V.label (R a) i = step V.label (V.transportedFrame γ).val i

omit [IrreducibleSpace X] in
theorem nearArithmeticSector_of_cost {K : Type} [TopologicalSpace K] [CompactSpace K] {j : ℕ} {x : X}
    {S : HolomorphicSector M x K j} {m N : ℕ} (hs : E.InSector S m)
    (hb : ∀ᶠ a in (I : Filter ℕ), M.pointsOf E.y a ∈ M.chartBounded (u a^N)) : E.NearArithmeticSector := by
  refine ⟨x,K,inferInstance,inferInstance,j,S,m,N,E.y,fun a => frameValue E.S (E.x a),?_,?_⟩
  · intro i j
    simpa only [sub_self] using negligible_zero I u g
  filter_upwards [E.base.mem,hb,hs] with a hy hb hs
  exact ⟨hy.1,hb,hs⟩

include hu in
theorem nearby_of_arithmetic_sector (h : E.NearArithmeticSector)
    (hs : M.Smooth) {A : Set X} (hA : V.HasPointHeightWitnesses A)
    (hz : ∀ a, Z a ∈ optima V.data.e (M.arithmeticInside A))
    (hc : ∀ a, M.chartCost (Z a) ≤ u a) : E.NearbyReferenceBounds := by
  classical
  obtain ⟨x,K,tK,cK,j,S,m,N,y,R,hR,h⟩ := h
  letI := tK
  letI := cK
  obtain ⟨Y,b,hb,hY,hh⟩ := hA.bounds hu.2 hz hc (N := N) (h.mono fun _ h => ⟨h.1,h.2.1⟩)
  obtain ⟨C,d,hd⟩ := V.sector_sample_of_bits hs S m
  let v := fun a => bandBits (u a) * d + b a
  have hv : Subpower I v u := ((subpower_bandBits hu.2).mul (subpower_const hu.2 d)).add hu.2 hb
  let T := {H : Mat r // Polarized V.weight V.label (V.Q x) H}
  let P (a : ℕ) (H : T) :=
    pointBasisHeight V.weight V.label H.val ≤ 2^(v a) ∧
      Filtered.rank (parabolicSpace V.label H.val)
        (lieSpace (rational_pointGroup V.weight V.label H.val H.property.basis)) ≤ V.data.a (Z a) ∧
      R a ∈ arithmeticFrameClosure
        (orbitFrames V.label (pointGroup V.weight V.label H.val) H.val)
  let H (a : ℕ) : T := if ha : ∃ t, P a t then ha.choose else ⟨_,V.polarized _ _ (V.covers x)⟩
  refine ⟨v,fun _ => V.Q x,fun a => (H a).val,R,fun a => (H a).property,hv,hR,?_⟩
  filter_upwards [h,hY,hh C] with a ha hY hh
  obtain ⟨_,_,p,z,γ,hγ,hz,hz',h₀,hf⟩ := ha
  obtain ⟨B,hB,hh,hr,ho⟩ := hd _ _ _ _ _ _ _ hγ hz hz' hY.1 hh
  have he : ∃ t, P a t := by
    refine ⟨⟨B,hB⟩,hh,hr.le.trans hY.2,?_⟩
    obtain ⟨hdet,T,hT,hf⟩ := mem_orbitFrames_of_step_eq h₀ hf ho
    exact ⟨hdet,fun _ hq => hq _ ⟨hdet,T,realIdentityGroup_subset hT,hf⟩⟩
  change P a (H a)
  rw [show H a = he.choose from dif_pos he]
  exact he.choose_spec

end SectorJetData
end
end ZilberPink.Coordinates.Variation
