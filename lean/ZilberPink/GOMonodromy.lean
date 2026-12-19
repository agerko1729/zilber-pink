import ZilberPink.GOAvoid
import ZilberPink.GOExtension
import ZilberPink.FATorus

/-!
# Monodromy and fixed parts on an open restriction

For a regular map identifying the classical source with
a Zariski open of a smooth base, paths avoiding the
complement lift uniquely. The full monodromy is unchanged.
-/

namespace ZilberPink.Coordinates

open Set Topology
open scoped Topology

variable {X T : Type} [TopologicalSpace X] [TopologicalSpace T]
    {n m r : ℕ} {M : ProjectiveModel X n} {N : ProjectiveModel T m} {f : T → X}

namespace ProjectiveModel.RegularInCharts

theorem exists_lift_path (hf : N.RegularInCharts M f) (he : IsEmbedding hf.onPoints) {x y : T}
    (γ : Path (M.point (f x)) (M.point (f y))) (hγ : range γ ⊆ M.value ⁻¹' range f) :
    ∃ δ : Path (N.point x) (N.point y), hf.onPath δ = γ := by
  have hh (t : unitInterval) : ∃ a : N.Points, hf.onPoints a = γ t := by
    obtain ⟨b, hb⟩ := hγ (mem_range_self t)
    exact ⟨N.point b, congrArg M.point hb⟩
  choose u hu using hh
  have h : hf.onPoints ∘ u = γ := funext hu
  have hc : Continuous u := he.isInducing.continuous_iff.mpr (h.symm ▸ γ.continuous)
  have hx : u 0 = N.point x := he.injective ((hu 0).trans γ.source)
  have hy : u 1 = N.point y := he.injective ((hu 1).trans γ.target)
  let δ : Path (N.point x) (N.point y) := ⟨⟨u, hc⟩, hx, hy⟩
  exact ⟨δ, Path.ext h⟩

end ProjectiveModel.RegularInCharts

namespace Variation

variable [IrreducibleSpace X] (V : Variation M r) (hf : N.RegularInCharts M f)
    (hs : M.Smooth) (ho : IsOpen (range f)) (he : IsEmbedding hf.onPoints) {x z : T}

include hs ho he

theorem exists_pullback_transport (γ : Path (M.point (f x)) (M.point (f z))) :
    ∃ δ : Path (N.point x) (N.point z), (V.pullback hf).transportChange δ = V.transportChange γ := by
  obtain ⟨η, hη, h⟩ := V.exists_transport_in_open hs ho (mem_range_self x) (mem_range_self z) γ
  obtain ⟨δ, hd⟩ := hf.exists_lift_path he η hη
  exact ⟨δ, by rw [V.pullback_transportChange hf δ, hd, h]⟩

theorem pullback_monodromyGroup_eq (z : T) :
    (V.pullback hf).monodromyGroup z = V.monodromyGroup (f z) := by
  refine le_antisymm (V.pullback_monodromyGroup_le hf z) ?_
  rintro _ ⟨γ, rfl⟩
  exact V.exists_pullback_transport hf hs ho he γ

theorem finiteOrbit_pullback_iff (v : Vec r) :
    (V.pullback hf).FiniteMonodromyOrbit z v ↔ V.FiniteMonodromyOrbit (f z) v := by
  unfold FiniteMonodromyOrbit
  rw [V.pullback_monodromyGroup_eq hf hs ho he z]

variable (hk : M.ClassicallyCompact) {v : Vec r}
include hk

theorem transport_hodgeComponent_open (hv : (V.pullback hf).FiniteMonodromyOrbit z v)
    (γ : Path (N.point z) (N.point x)) (p : ℤ) :
    ((V.pullback hf).transportChange γ).l.mulVec (hodgeComponent V.label (V.H (f z) (f z)) v p) =
      hodgeComponent V.label (V.H (f x) (f x)) (((V.pullback hf).transportChange γ).l.mulVec v) p := by
  rw [V.pullback_transportChange hf]
  exact V.transport_hodgeComponent hs hk ((V.finiteOrbit_pullback_iff hf hs ho he v).mp hv) (hf.onPath γ) p

theorem finiteOrbit_hodgeComponent_open (hv : (V.pullback hf).FiniteMonodromyOrbit z v) (p : ℤ) :
    (V.pullback hf).FiniteMonodromyOrbit z (hodgeComponent V.label (V.H (f z) (f z)) v p) := by
  rw [V.finiteOrbit_pullback_iff hf hs ho he] at hv ⊢
  exact V.finiteOrbit_hodgeComponent hs hk hv p

theorem domainGeometry_open [IrreducibleSpace T] (ht : N.Smooth) {Γ : Subgroup (RationalChange r)}
    (hΓ : (V.pullback hf).monodromyGroup z ≤ Γ) (hl : (V.pullback hf).DomainLevel ht z Γ) :
    (V.pullback hf).DomainGeometry hΓ := by
  have hΓ' : V.monodromyGroup (f z) ≤ Γ := (V.pullback_monodromyGroup_eq hf hs ho he z) ▸ hΓ
  exact V.domainGeometry_of_compact_extension hf hs ht hΓ' hΓ ho hk hl

end Variation
end ZilberPink.Coordinates
