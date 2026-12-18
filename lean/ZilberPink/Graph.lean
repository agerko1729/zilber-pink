import ZilberPink.Subvariety
import ZilberPink.Transfer
import Mathlib.Topology.LocallyClosed

/-!
# Taking closures of graphs in a larger ambient space (§8)

We use only topology. An open embedding suffices in the closure of the
graph. More generally one can work directly in the ambient space with
a locally closed embedding. The defect must be preserved under this
identification in order to apply the optimality transfer.
-/

namespace ZilberPink.Graph

open Set Topology

variable {C Y : Type*} [TopologicalSpace C] [TopologicalSpace Y]
  {i : C → Y} (hi : IsEmbedding i)

theorem preimage_closure_image (hi : IsEmbedding i) {A : Set C} (hA : IsClosed A) :
    i ⁻¹' closure (i '' A) = A :=
  (hi.closure_eq_preimage_closure_image A).symm.trans hA.closure_eq

/-- A subvariety is identified with the closure of its embedded image. -/
def embedding : Subvariety C ↪o Set Y :=
  OrderEmbedding.ofMapLEIff (fun Z => closure (i '' (Z : Set C))) (by
    intro Z W
    constructor
    · intro h
      have h' := preimage_mono (f := i) h
      rwa [preimage_closure_image hi Z.isClosed, preimage_closure_image hi W.isClosed] at h'
    · exact fun h => closure_mono (image_mono h))

theorem embedding_apply (Z : Subvariety C) : embedding hi Z = closure (i '' (Z : Set C)) :=
  rfl

theorem embedding_meets (Z : Subvariety C) : (embedding hi Z ∩ range i).Nonempty := by
  obtain ⟨x, hx⟩ := Z.isIrreducible.nonempty
  exact ⟨i x, subset_closure ⟨x, hx, rfl⟩, mem_range_self x⟩

/-- The eligible subvarieties of an ambient closed input, given as sets. -/
def loci (B : Set Y) : Set (Set Y) := {W | IsIrreducible W ∧ IsClosed W ∧ W ⊆ B}

theorem lands (A : Set C) : embedding hi '' inside A ⊆ loci (closure (i '' A)) := by
  rintro _ ⟨Z, hz, rfl⟩
  exact ⟨(Z.isIrreducible.image i hi.continuous.continuousOn).closure, isClosed_closure,
    closure_mono (image_mono hz)⟩

/-- All ambient irreducible closed sets meeting an open embedding
are obtained from their inverse images. -/
theorem in_range_of_open (ho : IsOpenEmbedding i) (W : Set Y) (hc : IsClosed W)
    (hw : IsIrreducible W) (hmeet : (W ∩ range i).Nonempty) :
    W ∈ range (embedding ho.isEmbedding) := by
  have hp := hw.preimage ho hmeet
  refine ⟨⟨i ⁻¹' W, hp, hc.preimage ho.continuous⟩, ?_⟩
  exact closure_image_preimage_of_isPreirreducible i ho.isOpenMap W hp.nonempty hw.2 hc

theorem irreducible_of_image (hi : IsEmbedding i) {Z : Set C}
    (h : IsIrreducible (i '' Z)) : IsIrreducible Z := by
  obtain ⟨_, x, hx, _⟩ := h.nonempty
  refine ⟨⟨x, hx⟩, ?_⟩
  intro u v hu hv hu' hv'
  obtain ⟨a, ha, rfl⟩ := hi.isInducing.isOpen_iff.mp hu
  obtain ⟨b, hb, rfl⟩ := hi.isInducing.isOpen_iff.mp hv
  obtain ⟨w, hw, hw'⟩ := hu'
  obtain ⟨z, hz, hz'⟩ := hv'
  obtain ⟨_, ⟨t, ht, rfl⟩, hta, htb⟩ := h.2 a b ha hb
    ⟨i w, ⟨w, hw, rfl⟩, hw'⟩ ⟨i z, ⟨z, hz, rfl⟩, hz'⟩
  exact ⟨t, ht, hta, htb⟩

omit [TopologicalSpace C] in
/-- For a locally closed embedding only ambient sets inside the
closure of the range are relevant. Their intersection with that
range is relatively open, hence dense if nonempty. -/
theorem closure_restrict (hl : IsLocallyClosed (range i)) {W : Set Y}
    (hw : W ∈ loci (closure (range i))) (hmeet : (W ∩ range i).Nonempty) :
    closure (i '' i ⁻¹' W) = W := by
  obtain ⟨U, V, hu, hv, he⟩ := hl
  have hV : W ⊆ V := hw.2.2.trans (closure_minimal (he ▸ inter_subset_right) hv)
  have heq : W ∩ range i = W ∩ U := by
    rw [he, ← inter_assoc, inter_eq_left.mpr (inter_subset_left.trans hV)]
  rw [image_preimage_eq_inter_range, heq]
  exact (closure_minimal inter_subset_left hw.2.1).antisymm
    (subset_closure_inter_of_isPreirreducible_of_isOpen hw.1.2 hu (heq ▸ hmeet))

/-- The image of an input consists exactly of its closure's subvarieties
meeting the embedded base. This includes reducible and empty inputs. -/
theorem image_inside (hl : IsLocallyClosed (range i)) {A : Set C} (hA : IsClosed A) :
    embedding hi '' inside A =
      loci (closure (i '' A)) ∩ {W | (W ∩ range i).Nonempty} := by
  apply Subset.antisymm
  · rintro _ ⟨Z, hz, rfl⟩
    exact ⟨lands hi A ⟨Z, hz, rfl⟩, embedding_meets hi Z⟩
  · rintro W ⟨⟨hw, hc, hsub⟩, hmeet⟩
    have he := closure_restrict hl
      ⟨hw, hc, hsub.trans (closure_mono (image_subset_range _ _))⟩ hmeet
    have hp : IsIrreducible (i ⁻¹' W) :=
      irreducible_of_image hi (isIrreducible_iff_closure.mp (he.symm ▸ hw))
    refine ⟨⟨i ⁻¹' W, hp, hc.preimage hi.continuous⟩, ?_, he⟩
    change i ⁻¹' W ⊆ A
    rw [← preimage_closure_image hi hA]
    exact preimage_mono hsub


/-- An irreducible enlargement in the ambient input still meets the
open part and hence is the closure of a source subvariety. -/
theorem upward (hl : IsLocallyClosed (range i)) {A : Set C} (hA : IsClosed A) :
    ∀ x ∈ embedding hi '' inside A, ∀ y ∈ loci (closure (i '' A)),
      x < y → y ∈ embedding hi '' inside A := by
  rw [image_inside hi hl hA]
  rintro x ⟨_, u, hx, hu⟩ y hy hxy
  exact ⟨hy, u, hxy.le hx, hu⟩

theorem upward_of_open (ho : IsOpenEmbedding i) {A : Set C} (hA : IsClosed A) :
    ∀ x ∈ embedding ho.isEmbedding '' inside A, ∀ y ∈ loci (closure (i '' A)),
      x < y → y ∈ embedding ho.isEmbedding '' inside A :=
  upward ho.isEmbedding ho.isOpen_range.isLocallyClosed hA

/-- For the induced defect, the optima of the input correspond
precisely to the optima of its closure that meet the open part. -/
theorem image_optima (hl : IsLocallyClosed (range i)) {A : Set C} (hA : IsClosed A)
    (d : Set Y → ℤ) :
    embedding hi '' optima (d ∘ embedding hi) (inside A) =
      optima d (loci (closure (i '' A))) ∩ {W | (W ∩ range i).Nonempty} := by
  rw [← optima_on_image]
  ext W
  constructor
  · rintro ⟨hw, hopt⟩
    refine ⟨⟨lands hi A hw, ?_⟩, ?_⟩
    · exact fun V hv hlt => hopt V (upward hi hl hA W hw V hv hlt) hlt
    · rw [image_inside hi hl hA] at hw
      exact hw.2
  · rintro ⟨⟨hw, hopt⟩, hmeet⟩
    refine ⟨?_, fun V hv => hopt V (lands hi A hv)⟩
    rw [image_inside hi hl hA]
    exact ⟨hw, hmeet⟩

theorem finite_optima (hl : IsLocallyClosed (range i)) {A : Set C} (hA : IsClosed A)
    {d : Set Y → ℤ} (hf : (optima d (loci (closure (i '' A)))).Finite) :
    (optima (d ∘ embedding hi) (inside A)).Finite := by
  have h : (embedding hi '' optima (d ∘ embedding hi) (inside A)).Finite := by
    rw [image_optima hi hl hA d]
    exact hf.subset inter_subset_left
  exact h.of_finite_image (embedding hi).injective.injOn

end ZilberPink.Graph
