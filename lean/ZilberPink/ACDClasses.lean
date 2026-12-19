import ZilberPink.ACDSingle
import ZilberPink.ACDGeometry
import ZilberPink.BoundaryCounts

/-!
# Bounded class components from negative weight tests

In weight zero only the tensor format (1, 1) is needed. The
lists of bounded Hodge classes stabilize at the end in its
reference lattice, so all count thresholds extend.
-/

namespace ZilberPink.Coordinates.Variation

open Set Filter Tensor Topology
open scoped Topology

variable {X T : Type} [TopologicalSpace X] [TopologicalSpace T] {n r : ℕ}
    {M : ProjectiveModel X n} {V : Variation M r} {l : Filter X} {f : M.Points → T}

namespace LogFrameAt

variable (D : V.LogFrameAt l)

def classes (K : ℕ) (x : X) : Set (Vec r) :=
  boundedVectors V.label D.Q (D.F (D.t x) (D.L x)) K

theorem eventually_classes_iff (hw : V.weight = 0) (K : ℕ) :
    ∀ᶠ x in l, ∀ v, v ∈ D.classes K x ↔
      IntegralVec v ∧ D.Passes x (singleWord v) ∧ (pairing D.Q v v).re ≤ K := by
  filter_upwards [D.transport] with x hx v
  unfold Passes
  rw [hw,filtered_singleWord V.label hx.1]
  rfl

theorem eventually_class_of_frequently (hw : V.weight = 0) (K : ℕ) (v : Vec r)
    (hf : ∃ᶠ x in l, v ∈ D.classes K x) : ∀ᶠ x in l, v ∈ D.classes K x := by
  have he := D.eventually_classes_iff hw K
  have hp := (hf.and_eventually he).mono fun _ h => (h.2 v).mp h.1
  obtain ⟨_,hi,_,hb⟩ := hp.exists
  have ht := D.frame.eventually_filtered D.growth (hp.mono fun _ h => h.2.1)
  filter_upwards [he,D.growth.zero.eventually ht] with x hx ht
  exact (hx v).mpr ⟨hi,ht (D.L x),hb⟩

theorem constant_classes_of_finite (hw : V.weight = 0) (K : ℕ) {S : Set (Vec r)}
    (hs : S.Finite) (he : ∀ᶠ x in l, D.classes K x ⊆ S) :
    ∃ U : Set (Vec r), U.Finite ∧ ∀ᶠ x in l, D.classes K x = U ∧ V.classCount K x = U.ncard := by
  let U := {v ∈ S | ∃ᶠ x in l, v ∈ D.classes K x}
  have h' : ∀ᶠ x in l, ∀ v ∈ S, v ∈ D.classes K x ↔ v ∈ U := by
    refine (eventually_all_finite hs).mpr fun v hv => ?_
    by_cases hf : ∃ᶠ x in l, v ∈ D.classes K x
    · exact (D.eventually_class_of_frequently hw K v hf).mono fun _ h => iff_of_true h ⟨hv,hf⟩
    exact (not_frequently.mp hf).mono fun _ h => iff_of_false h (fun h' => hf h'.2)
  refine ⟨U,hs.subset fun _ h => h.1,?_⟩
  filter_upwards [he,h',D.transport] with x hx hu ht
  have he : D.classes K x = U := Subset.antisymm (fun v hv => (hu v (hx hv)).mp hv) (fun v hv => (hu v hv.1).mpr hv)
  obtain ⟨_,e,he'⟩ := ht
  exact ⟨he,(boundedVectors_ncard he' K).trans (congrArg ncard he)⟩

theorem WeightModel.constant_classes {D : V.LogFrameAt l} (B : D.WeightModel 1 1)
    (hw : V.weight = 0) (K : ℕ) :
    ∃ U : Set (Vec r), U.Finite ∧ ∀ᶠ x in l, D.classes K x = U ∧ V.classCount K x = U.ncard := by
  obtain ⟨S,hS⟩ := B.finite_balanced (K+1)
  refine D.constant_classes_of_finite hw K (S.finite_toSet.preimage singleWord_injective.injOn) ?_
  filter_upwards [hS,D.eventually_classes_iff hw K] with x hx he v hv
  obtain ⟨hi,hp,hb⟩ := (he v).mp hv
  have hle : (pair 1 1 D.Q (singleWord v) (singleWord v)).re ≤ ((K+1:ℕ):ℝ)^2 := by
    rw [pair_singleWord,Nat.cast_add,Nat.cast_one]
    nlinarith only [hb,Nat.cast_nonneg (α := ℝ) K,sq_nonneg (K:ℝ)]
  exact (hx _ (integral_singleWord hi) hp hle).1

end LogFrameAt

variable [IrreducibleSpace X] [CompactSpace T] (V) (hs : M.Smooth) (hw : V.weight = 0) (hf : IsInducing f)

include hs hw hf

theorem boundedComponents_of_end_counts
    (h : ∀ b ∈ closure (range f), b ∉ range f → ∀ K : ℕ,
      ∃ L : ℕ, ∀ᶠ x in comap (f ∘ M.point) (𝓝 b), V.classCount K x = L) : V.HasBoundedComponents := by
  apply V.boundedComponents_of_closed_counts hw hs.2
  intro K j
  let A := {x | j ≤ V.classCount K x}
  have ha : M.PlotAnalyticSet A := V.analytic_classCount hw K j
  change IsClosed A
  by_cases he : A = univ
  · exact he.symm ▸ isClosed_univ
  apply ha.isClosed_of_isCompact hs.2
  have hr : closure (f '' (M.value ⁻¹' A)) ⊆ range f := by
    intro b hb
    by_contra hn
    obtain ⟨L,hL⟩ := h b (closure_mono (image_subset_range _ _) hb) hn K
    obtain ⟨x,hx,hx'⟩ := ((ProjectiveModel.frequently_approach hb).and_eventually hL).exists
    have hh : ∀ᶠ y in comap (f ∘ M.point) (𝓝 b), y ∈ A := hL.mono fun y hy =>
      (show j ≤ V.classCount K x from hx).trans_eq (hx'.trans hy.symm)
    exact he (ha.eq_univ_of_approach hs hf.continuous hb hh)
  exact (hf.isCompact_preimage' isClosed_closure.isCompact hr).of_isClosed_subset (ha.isClosed_points hs.2)
    (fun x hx => subset_closure (mem_image_of_mem f hx))

theorem boundedComponents_of_weightModels
    (h : ∀ b ∈ closure (range f), b ∉ range f →
      ∃ D : V.LogFrameAt (comap (f ∘ M.point) (𝓝 b)), Nonempty (D.WeightModel 1 1)) :
    V.HasBoundedComponents := by
  apply V.boundedComponents_of_end_counts hs hw hf
  intro b hb hn K
  obtain ⟨D,⟨B⟩⟩ := h b hb hn
  obtain ⟨U,_,hU⟩ := B.constant_classes hw K
  exact ⟨U.ncard,hU.mono fun _ h => h.2⟩

end ZilberPink.Coordinates.Variation
