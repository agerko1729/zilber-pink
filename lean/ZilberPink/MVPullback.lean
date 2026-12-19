import ZilberPink.MVCover
import ZilberPink.MVSpace
import ZilberPink.MVBasis
import ZilberPink.MOFull

/-!
# The moving adjoint variation on a finite cover

Equality of the monodromy Lie spaces identifies the two
saturated lattices in every original marking. Their changes
of basis respect the Hodge operators and the transitions
on the common refinement of the two systems of patches.
-/

namespace ZilberPink.Coordinates.Variation

open Set EndHodge

variable {X T : Type} [TopologicalSpace X] [TopologicalSpace T] {n m r : ℕ}
    {M : ProjectiveModel X n} {N : ProjectiveModel T m} {f : T → X}
    (V : Variation M r) (hf : N.RegularInCharts M f)

theorem pullback_monodromySpace (hc : IsCoveringMap hf.onPoints) (h : ∀ x, (f ⁻¹' {x}).Finite) (z : T) :
    (V.pullback hf).monodromySpace z = V.monodromySpace (f z) :=
  congrArg subspace (V.pullback_monodromy_lie hf hc h z)

variable [IrreducibleSpace X] [IrreducibleSpace T] (hs : M.Smooth) (ht : N.Smooth)

theorem pullback_fullMonodromyLie_iff (ho : Function.Surjective f) (hc : IsCoveringMap hf.onPoints)
    (h : ∀ x, (f ⁻¹' {x}).Finite) (z : T) :
    (V.pullback hf).FullMonodromyLie ht z ↔ V.FullMonodromyLie hs (f z) := by
  unfold FullMonodromyLie
  rw [V.pullback_monodromy_lie hf hc h z]
  have he : lieSpace ((V.pullback hf).rational_genericGroup ht z) = lieSpace (V.rational_genericGroup hs (f z)) := by
    apply SetLike.coe_injective
    change lie ((V.pullback hf).genericGroup z) = lie (V.genericGroup (f z))
    rw [V.pullback_genericGroup hf hs ht ho.denseRange]
  rw [he]

namespace MonodromySplit

variable {V hf hs ht} {z : T}
    (D : V.MonodromySplit hs (f z)) (B : (V.pullback hf).MonodromySplit ht z)

theorem exists_pullback_identification (h : ∀ i, (V.pullback hf).monodromySpace i = V.monodromySpace (f i)) :
    let U := B.moving.variation
    let W := D.moving.variation.pullback hf
    ∃ (K : T → IntegralEmbedding D.s B.s) (L : T → IntegralEmbedding B.s D.s),
      (∀ i, (K i).entry = (L i).retract ∧ (L i).entry = (K i).retract) ∧
      (∀ i x, x ∈ U.patch i → x ∈ W.patch i →
        (K i).Compatible W.label (W.H i x) U.label (U.H i x) ∧
        (L i).Compatible U.label (U.H i x) W.label (W.H i x)) ∧
      ∀ i j x, x ∈ U.patch i → x ∈ W.patch i → x ∈ U.patch j → x ∈ W.patch j →
        (K i).entry * U.change i j x = W.change i j x * (K j).entry := by
  obtain ⟨E, he, ha, hc⟩ := B.exists_original_monodromy
  obtain ⟨F, hf', hb, hd⟩ := D.exists_original_monodromy
  have hm (i : T) : (E i).space = (F (f i)).space := (he i).trans ((h i).trans (hf' _).symm)
  refine ⟨fun i => (E i).basisChange (F (f i)) (hm i), fun i => (F (f i)).basisChange (E i) (hm i).symm,
    fun _ => ⟨rfl, rfl⟩, ?_, ?_⟩
  · intro i x hu hw
    have he' := ha i x hu
    have hf'' := hb (f i) (f x) hw
    exact ⟨IntegralEmbedding.basisChange_compatible (hm i) he' hf'',
      IntegralEmbedding.basisChange_compatible (hm i).symm hf'' he'⟩
  intro i j x hui hwi huj hwj
  exact IntegralEmbedding.basisChange_transition (hm i) (hm j) (hc _ _ _ hui huj) (hd _ _ _ hwi hwj)

theorem moving_pullback_subobjects (h : ∀ i, (V.pullback hf).monodromySpace i = V.monodromySpace (f i)) :
    B.moving.variation.LocalHodgeSubobject (D.moving.variation.pullback hf) ∧
      (D.moving.variation.pullback hf).LocalHodgeSubobject B.moving.variation := by
  let U := B.moving.variation
  let W := D.moving.variation.pullback hf
  obtain ⟨K, L, _, hk, _⟩ := D.exists_pullback_identification B h
  have hn (x : T) := (U.openPatch x x (U.covers x)).and (W.openPatch x x (W.covers x))
  constructor
  · refine ⟨rfl, fun x => ⟨x, x, (L x).A, (L x).rational_A, (L x).injective, (hn x).mono ?_⟩⟩
    exact fun y hy => ⟨hy.1, hy.2, (hk x y hy.1 hy.2).2⟩
  · refine ⟨rfl, fun x => ⟨x, x, (K x).A, (K x).rational_A, (K x).injective, (hn x).mono ?_⟩⟩
    exact fun y hy => ⟨hy.2, hy.1, (hk x y hy.1 hy.2).1⟩

theorem moving_pullback_representations (hc : IsCoveringMap hf.onPoints) (h : ∀ x, (f ⁻¹' {x}).Finite) :
    B.moving.variation.LocalHodgeRepresentation (D.moving.variation.pullback hf) ∧
      (D.moving.variation.pullback hf).LocalHodgeRepresentation B.moving.variation := by
  obtain ⟨h₁, h₂⟩ := D.moving_pullback_subobjects B (V.pullback_monodromySpace hf hc h)
  exact ⟨h₁.quotient.representation, h₂.quotient.representation⟩

end MonodromySplit
end ZilberPink.Coordinates.Variation
