import ZilberPink.CoverLoopExact
import Mathlib.Topology.Covering.Basic

/-!
# Injecting a fiber group through a covering

An open and closed part of the pullback of a covering has
injective fundamental group in the ambient target whenever
the restricted target has that property.
-/

namespace ZilberPink.PathCover

open Path.Homotopic.Quotient Set Topology Function Filter
open scoped Topology

variable {X S B T : Type} [TopologicalSpace X] [TopologicalSpace S] [TopologicalSpace B] [TopologicalSpace T]

theorem loops_comp (f : C(X,B)) (i : C(S,X)) (s : S) :
    FundamentalGroup.map (f.comp i) s = (FundamentalGroup.map f (i s)).comp (FundamentalGroup.map i s) := by
  apply MonoidHom.ext
  intro a
  obtain ⟨α,hα⟩ := mk_surjective a.toPath
  change FundamentalGroup.fromPath (mk α) = a at hα
  subst a
  rfl

theorem loops_injective_cover {p : C(X,B)} (hp : IsCoveringMap p) (x : X) :
    Injective (FundamentalGroup.map p x) := by
  intro a b he
  obtain ⟨α,hα⟩ := mk_surjective a.toPath
  obtain ⟨β,hβ⟩ := mk_surjective b.toPath
  change FundamentalGroup.fromPath (mk α) = a at hα
  change FundamentalGroup.fromPath (mk β) = b at hβ
  subst a
  subst b
  change mk α = mk β
  apply Path.Homotopic.Quotient.eq.mpr
  apply (hp.homotopicRel_iff_comp ⟨0,.inl rfl,α.source.trans β.source.symm⟩).mpr
  exact Path.Homotopic.Quotient.eq.mp (show mk (α.map p.continuous) = mk (β.map p.continuous) from he)

theorem covering_clopen [T2Space S] {j : C(S,X)} (hj : IsEmbedding j) (hc : IsClopen (range j)) :
    IsCoveringMap j := by
  have h := (show IsOpenEmbedding j from ⟨hj,hc.2⟩).isLocalHomeomorph
  have hh := (show IsClosedEmbedding j from ⟨hj,hc.1⟩).isClosedMap
  intro y
  apply hh.isEvenlyCovered_of_openPartialHomeomorph ((finite_singleton y).preimage hj.injective.injOn)
  intro x _
  obtain ⟨e,hx,he⟩ := h x
  exact ⟨e,hx,he.symm⟩

theorem loops_injective_projected [T2Space S] [T1Space T]
    (p : C(X,B)) (i : C(S,X)) (u : C(X,T)) (U : Set B) (b : T)
    (hc : IsCoveringMap p) (he : IsEmbedding i) (hr : range i = u ⁻¹' {b})
    (hi : ∀ x, u x = b → p x ∈ U)
    (ho : ∀ x, u x = b → ∀ᶠ y in 𝓝 x, p y ∈ U → u y = b)
    (hU : ∀ z : U, Injective (FundamentalGroup.map (⟨Subtype.val,continuous_subtype_val⟩ : C(U,B)) z))
    (s : S) : Injective (FundamentalGroup.map (p.comp i) s) := by
  let W := p ⁻¹' U
  let j : C(S,W) := ⟨fun t => ⟨i t,hi _ (hr.subset (mem_range_self t))⟩,i.continuous.subtype_mk _⟩
  let r : C(W,U) := ⟨U.restrictPreimage p,(hc.restrictPreimage U).continuous⟩
  let k : C(U,B) := ⟨Subtype.val,continuous_subtype_val⟩
  have hj : IsEmbedding j := IsEmbedding.of_comp j.continuous continuous_subtype_val he
  have hq : range j = (u ∘ Subtype.val) ⁻¹' {b} := by
    ext x
    constructor
    · rintro ⟨y,rfl⟩
      exact hr.subset (mem_range_self y)
    intro hx
    obtain ⟨y,hy⟩ := hr.symm.subset hx
    exact ⟨y,Subtype.ext hy⟩
  have ht : IsClopen (range j) := by
    rw [hq]
    refine ⟨isClosed_singleton.preimage (u.continuous.comp continuous_subtype_val),isOpen_iff_mem_nhds.mpr ?_⟩
    intro x hx
    exact ((continuous_subtype_val.tendsto x).eventually (ho _ hx)).mono fun t ht => ht t.property
  change Injective (FundamentalGroup.map (k.comp (r.comp j)) s)
  rw [loops_comp,loops_comp]
  exact (hU _).comp ((loops_injective_cover (p := r) (hc.restrictPreimage U) _).comp
    (loops_injective_cover (covering_clopen hj ht) s))

end ZilberPink.PathCover
