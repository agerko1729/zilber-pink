import ZilberPink.PointMotionMetric
import ZilberPink.ABOGerms
import ZilberPink.ResolutionAtlas

/-!
# Logarithmic depth and the Weil form in boundary markings

Moderateness and the base residue test alone suffice for
every fixed strip. A single choice of paths can be made
before choosing the subvarieties and the comparison scale.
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


variable {x : X} {T : M.BoundaryChart} {S : HolomorphicSector M x T.K T.k}

def InStrip (S : HolomorphicSector M x T.K T.k) (A : ℝ) : Prop :=
  ∀ᶠ a in (I : Filter ℕ), ∃ (p : T.K) (z : Vec T.k) (γ : Path (M.point (E.y a)) (M.point x)),
    S.lift (p,z) = ⟨M.point (E.y a),.mk γ.symm⟩ ∧ (∀ i, 1 ≤ (z i).im) ∧
    (∀ i, |(z i).re| ≤ A) ∧ (frameValue E.S (E.x a)).det ≠ 0 ∧
    ∀ i, step V.label (frameValue E.S (E.x a)) i = step V.label (V.transportedFrame γ).val i

include hu in
theorem sector_of_strip (hM : M.StableOverAlgebraics) (hS : T.IsLift S)
    {A : ℝ} (h : E.InStrip S A) : ∃ m, E.InSector S m := by
  obtain ⟨R,k,hR,hT⟩ := T.strip_decay hM hS A
  obtain ⟨B,hB⟩ := exists_nat_ge (2+2*R)
  obtain ⟨c,hc⟩ := exists_nat_ge g
  have hm (i) : Moderate I u g (fun a => M.chart E.j (E.y a) i) := by
    apply (E.sample.point (E.idx i)).of_norm_le
    filter_upwards [E.coords] with a ha
    rw [ha]
    rfl
  have hb : M.BaseSamples I u c E.j Z E.y :=
    E.base.move hu hc hm E.base.mem (fun _ => by simpa only [sub_self] using negligible_zero I u g)
  have ht := hb.fixed_separation hu.2 (fun i s hs => hm i s (hc.trans_lt hs)) k
  refine ⟨c+2,?_⟩
  filter_upwards [h,ht,hu.2.eventually (eventually_ge_atTop B)] with a ha ht hu
  obtain ⟨p,z,γ,he,hz,hr,hd,hf⟩ := ha
  refine ⟨p,z,γ,he,hz,?_,hd,hf⟩
  have hh := hT p z (E.y a) (congrArg PathCover.Total.proj he) hz hr
  have hn := ht.sector_depth (by positivity) hR zero_lt_one (fun i => zero_le_one.trans (hz i)) hh
  let t : ℝ := u a
  have hbig : 2+2*R ≤ t := hB.trans (Nat.cast_le.mpr hu)
  have ht' : 1 ≤ t := by linarith only [hbig,hR]
  change ‖z‖ ≤ R + (t^(c+1)+R)/1 at hn
  change 1+‖z‖ ≤ t^(c+2)
  calc
    _ ≤ 1+2*R + t^(c+1) := by linarith only [hn]
    _ ≤ (1+2*R)*t^(c+1) + t^(c+1) := add_le_add_left
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ ht')) _
    _ = t^(c+1)*(2+2*R) := by ring
    _ ≤ t^(c+1)*t := mul_le_mul_of_nonneg_left hbig (by positivity)
    _ = _ := (pow_succ t (c+1)).symm

include hu in
theorem markedMetric_of_strip (hs : M.Smooth) (hM : M.StableOverAlgebraics) (hS : T.IsLift S)
    {A : ℝ} (h : E.InStrip S A) : ∃ m, E.MarkedMetric x m := by
  obtain ⟨m,hm⟩ := E.sector_of_strip hu hM hS h
  exact E.markedMetric_of_sector hu hs hm

end SectorJetData

theorem exists_jet_markings (hs : M.Smooth) (hM : M.StableOverAlgebraics) (x : X) :
    ∃ γ : ∀ y, Path (M.point y) (M.point x),
      ∀ (I : Ultrafilter ℕ) (u : ℕ → ℕ) (g : ℝ) (Z : ℕ → Subvariety X) (E : V.SectorJetData I u g Z),
        0 ≤ g → Tendsto u (I : Filter ℕ) atTop →
        (∀ᶠ a in (I : Filter ℕ), (frameValue E.S (E.x a)).det ≠ 0 ∧
          ∀ i, step V.label (frameValue E.S (E.x a)) i = step V.label (V.transportedFrame (γ (E.y a))).val i) →
        ∃ m, E.MarkedMetric x m := by
  classical
  obtain ⟨C,hC⟩ := M.hasBoundaryAtlas
  choose S hS using fun D : C => D.val.exists_lift hs x
  have he (y : X) : ∃ (γ : Path (M.point y) (M.point x)) (D : C) (p : D.val.K) (z : Vec D.val.k),
      (S D).lift (p,z) = ⟨M.point y,.mk γ.symm⟩ ∧ (∀ i, 1 ≤ (z i).im) ∧ ∀ i, |(z i).re| ≤ Real.pi := by
    obtain ⟨D,hD,hy⟩ := hC y
    obtain ⟨p,z,γ,hγ,hz,hr,_⟩ := D.covered_lift (hS ⟨D,hD⟩) hy
    exact ⟨γ,⟨D,hD⟩,p,z,hγ,hz,hr⟩
  choose γ hγ using he
  refine ⟨γ,fun I u g Z E hg hu hf => ?_⟩
  obtain ⟨D,hD⟩ := Ultrafilter.eventually_exists_iff.mp (Eventually.of_forall (f := (I : Filter ℕ)) fun a => hγ (E.y a))
  refine E.markedMetric_of_strip ⟨hg,hu⟩ hs hM (hS D) (A := Real.pi) ?_
  filter_upwards [hf,hD] with a hf hD
  obtain ⟨p,z,he,hz,hr⟩ := hD
  exact ⟨p,z,γ _,he,hz,hr,hf⟩

end
end ZilberPink.Coordinates.Variation
