import ZilberPink.EmbeddingChart
import ZilberPink.CompactArcs
import ZilberPink.ArcRegularity

/-!
# A closed germ after adjoining one limit point

If adjoining the given point to the attained
coordinates gives a finite union of holomorphic
arc germs, it already describes the closure
in a neighborhood of that point.
-/

namespace ZilberPink

open Filter Set
open scoped Topology

namespace ComplexGerms

theorem ZerosAt.near_closed {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {S : Set E} {x : E} (ha : ZerosAt S x) : ∀ᶠ y in 𝓝 x, y ∈ closure S → y ∈ S := by
  obtain ⟨F,hF,he⟩ := ha
  have hc : ∀ᶠ y in 𝓝 x, ∀ f ∈ F, ContinuousAt f y :=
    (eventually_all_finset _).mpr fun f hf => (hF f hf).eventually_analyticAt.mono fun _ h => h.continuousAt
  filter_upwards [hc,he.eventually_nhds] with y hy he hm
  apply he.self_of_nhds.mpr
  intro f hf
  by_contra hn
  obtain ⟨z,hz,h,hh⟩ := ((mem_closure_iff_frequently.mp hm).and_eventually
    (he.and ((hy f hf).eventually_ne hn))).exists
  exact hh (h.mp hz f hf)

end ComplexGerms

namespace Coordinates.DomainQuotient.EmbeddingChart

open ComplexGerms

variable {r k : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
    {Γ : Subgroup (RationalChange r)} {D : Set (polarizedFrames w a Q)}
    {A : Set (DomainQuotient Γ D)} {x : DomainQuotient Γ D} (L : EmbeddingChart x k)

theorem closure_of_arcs (hx : x ∈ closure A) {ι : Type} [Finite ι] {c : ι → ℂ → Vec k}
    (ha : ∀ i, AnalyticAt ℂ (c i) 0) (h₀ : ∀ i, c i 0 = L.coord x)
    (he : 𝓝[insert (L.coord x) (L.coord '' (A ∩ L.region))] (L.coord x) = ⨆ i, map (c i) (𝓝 0)) :
    ZerosAt (L.coord '' (closure A ∩ L.region)) (L.coord x) ∧
    ∀ᶠ y in 𝓝 x, y ∈ closure A → y ≠ x → y ∈ A ∧ Regular (closure A) y 1 := by
  let S := insert (L.coord x) (L.coord '' (A ∩ L.region))
  let T := L.coord '' (closure A ∩ L.region)
  have ht : S ⊆ T := insert_subset ⟨x,⟨hx,L.mem⟩,rfl⟩ (image_mono (inter_subset_inter_left _ subset_closure))
  have hs : T ⊆ closure S := by
    rintro t ⟨y,⟨hy,hm⟩,rfl⟩
    apply mem_closure_iff_nhds.mpr
    intro U hU
    obtain ⟨z,⟨hu,hz⟩,hz'⟩ := mem_closure_iff_nhds.mp hy _
      (inter_mem ((L.continuous y hm).preimage_mem_nhds hU) (L.isOpen.mem_nhds hm))
    exact ⟨L.coord z,hu,Or.inr ⟨z,⟨hz',hz⟩,rfl⟩⟩
  have hS : ZerosAt S (L.coord x) := zerosAt_of_arcs ha h₀ he
  have hh : ∀ᶠ y in 𝓝 (L.coord x), y ∈ S ↔ y ∈ T := hS.near_closed.mono fun _ h => ⟨fun hm => ht hm,fun hm => h (hs hm)⟩
  have he' : 𝓝[T] (L.coord x) = ⨆ i, map (c i) (𝓝 0) :=
    (nhdsWithin_eq_iff_eventuallyEq.mpr (hh.mono fun _ h => propext h.symm)).trans he
  refine ⟨hS.congr hh,?_⟩
  have hu := regularAt_of_arcs ha h₀ he'
  filter_upwards [L.isOpen.mem_nhds L.mem,(L.continuous x L.mem).eventually (hh.and hu)] with y hy hh hc hn
  have ht : L.coord y ∈ T := ⟨y,⟨hc,hy⟩,rfl⟩
  have hn' : L.coord y ≠ L.coord x := fun h => hn (L.injective hy L.mem h)
  obtain ⟨z,⟨hz,hr⟩,he⟩ := (hh.1.mpr ht).resolve_left hn'
  exact ⟨(L.injective hr hy he) ▸ hz,(L.regular_iff hy hc 1).mpr (hh.2 ht hn')⟩

end Coordinates.DomainQuotient.EmbeddingChart
end ZilberPink
