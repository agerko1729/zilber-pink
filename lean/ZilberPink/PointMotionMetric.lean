import ZilberPink.PointMotionHeight
import ZilberPink.PointSectorReference

/-!
# Arithmetic references without sector coordinates

A polynomial bound on the diagonal of the transported
Weil form in a fixed reference lattice suffices.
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


variable {x : X} {m : ℕ}

def MarkedMetric (x : X) (m : ℕ) : Prop :=
  ∀ᶠ a in (I : Filter ℕ), ∃ γ : Path (M.point (E.y a)) (M.point x),
    (∀ i, (weilForm V.weight V.label (V.Q x) (V.transportedFrame γ).val i i).re ≤ (u a:ℝ)^m) ∧
      (frameValue E.S (E.x a)).det ≠ 0 ∧
        ∀ i, step V.label (frameValue E.S (E.x a)) i = step V.label (V.transportedFrame γ).val i

include hu in
theorem markedMetric_of_sector (hs : M.Smooth) {K : Type} [TopologicalSpace K] [CompactSpace K]
    {j : ℕ} {S : HolomorphicSector M x K j} (h : E.InSector S m) :
    ∃ d, E.MarkedMetric x d := by
  obtain ⟨C,N,_,hc⟩ := V.sector_diagonal hs S
  refine ⟨m*N+1,?_⟩
  filter_upwards [h,hu.2.eventually (eventually_ge_atTop C)] with a h hu
  obtain ⟨p,z,γ,hγ,hz,hz',hd,he⟩ := h
  refine ⟨γ,fun i => ?_,hd,he⟩
  rw [pow_succ,pow_mul,mul_comm]
  exact (hc _ _ hz _ _ hγ i).trans (mul_le_mul (Nat.cast_le.mpr hu)
    (pow_le_pow_left₀ (by positivity) hz' _) (by positivity) (Nat.cast_nonneg _))

include hu in
theorem nearby_of_arithmetic_metric (hs : M.Smooth) {A : Set X} (hA : V.HasPointHeightWitnesses A)
    (hz : ∀ a, Z a ∈ optima V.data.e (M.arithmeticInside A))
    (hc : ∀ a, M.chartCost (Z a) ≤ u a) {y : ℕ → X} {N : ℕ} {R : ℕ → Mat r}
    (hR : ∀ i j, Negligible I u g (fun a => frameValue E.S (E.x a) i j - R a i j))
    (h : ∀ᶠ a in (I : Filter ℕ), y a ∈ (Z a : Set X) ∧ M.pointsOf y a ∈ M.chartBounded (u a^N) ∧
      ∃ γ : Path (M.point (y a)) (M.point x),
        (∀ i, (weilForm V.weight V.label (V.Q x) (V.transportedFrame γ).val i i).re ≤ (u a:ℝ)^m) ∧
        (R a).det ≠ 0 ∧ ∀ i, step V.label (R a) i = step V.label (V.transportedFrame γ).val i) :
    E.NearbyReferenceBounds := by
  classical
  obtain ⟨Y,b,hb,hY,hh⟩ := hA.bounds hu.2 hz hc (N := N) (h.mono fun _ h => ⟨h.1,h.2.1⟩)
  obtain ⟨C,d,hd⟩ := V.metric_sample_of_bits hs x m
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
  filter_upwards [h,hY,hh C,hu.2.eventually (eventually_ge_atTop 1)] with a ha hY hh hu
  obtain ⟨_,_,γ,hγ,h₀,hf⟩ := ha
  obtain ⟨B,hB,hh,hr,ho⟩ := hd _ _ _ _ γ hu hγ hY.1 hh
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
