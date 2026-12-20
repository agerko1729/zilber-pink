import ZilberPink.HeckeDegreeLocus
import ZilberPink.FMFiber
import ZilberPink.SPModelObj

/-!
# Hodge pieces on the germ of the arithmetic envelope

Classical density of the conjugates in the envelope extends a
locally closed condition from nearby conjugates to the germ. For
membership in one Hodge piece use the continuity of the two
opposed filtrations in the given marking.
-/

namespace ZilberPink.Coordinates

open Set Filter
open scoped Topology

variable {B : ModelObj}

private theorem near_of_conjugates (hb : B.M.StableOverAlgebraics) (t : B.X) {P : B.X → Prop}
    (hc : B.M.Near t (fun x => B.M.Near x (fun y => P y → P x)))
    (h : B.M.Near t (fun s => (∃ σ, hb.act σ t = s) → P s)) :
    B.M.Near t (fun s => s ∈ (hb.envelope (ZilberPink.point t) : Set B.X) → P s) := by
  let Y := hb.envelope (ZilberPink.point t)
  have hd := hb.dense_generic_orbit Y (hb.le_envelope (ZilberPink.point t) (mem_singleton t)) Subset.rfl
  have he : ∀ᶠ s in 𝓝 (B.M.point t), (∃ σ, hb.act σ t = B.M.value s) → P (B.M.value s) :=
    (B.M.eventually_point_iff t _).mpr h
  have hk : B.M.Near t (fun x => ∀ᶠ s in 𝓝 (B.M.point x),
      (∃ σ, hb.act σ t = B.M.value s) → P (B.M.value s)) :=
    (B.M.eventually_point_iff t _).mp (eventually_eventually_nhds.mpr he)
  refine (hc.and hk).mono ?_
  rintro x ⟨hx,hk⟩ hy
  let a : B.M.value ⁻¹' (Y : Set B.X) := ⟨B.M.point x,hy⟩
  have hc' : ∀ᶠ s in 𝓝 (B.M.point x), P (B.M.value s) → P x := (B.M.eventually_point_iff x _).mpr hx
  obtain ⟨s,hs,hu,hv⟩ := ((mem_closure_iff_frequently.mp (hd a)).and_eventually
    ((continuous_subtype_val.tendsto a).eventually (hk.and hc'))).exists
  exact hv (hu hs)

namespace Variation

variable {r : ℕ} (V : Variation B.M r)

theorem near_piece_of_conjugates (hb : B.M.StableOverAlgebraics) (t : B.X) (p : ℤ) (v : Vec r)
    (h : B.M.Near t (fun s => (∃ σ, hb.act σ t = s) → v ∈ piece V.label (V.H t s) p)) :
    B.M.Near t (fun s => s ∈ (hb.envelope (ZilberPink.point t) : Set B.X) →
      v ∈ piece V.label (V.H t s) p) := by
  refine near_of_conjugates hb t ?_ h
  refine (V.openPatch t t (V.covers t)).mono ?_
  intro x hx
  obtain ⟨F,hf,he⟩ := V.exists_continuousAt_flagFrame B.smooth hx
  have hp : ∀ᶠ y in 𝓝 (B.M.point x), Polarized V.weight V.label (V.Q t) (V.H t (B.M.value y)) :=
    (B.M.eventually_point_iff x _).mpr ((V.openPatch t x hx).mono fun _ h => V.polarized _ _ h)
  exact (B.M.eventually_point_iff x _).mp
    (FiniteMonodromy.eventually_piece (p:=p) (v:=fun _ => v) hf continuousAt_const he hp)

end Variation
end ZilberPink.Coordinates
