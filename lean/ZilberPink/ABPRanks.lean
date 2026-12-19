import ZilberPink.ABKImages
import ZilberPink.SampleOrbitRank

/-!
# Ranks under regular matching of periods

Suppose that both maps in a period match are regular. All three
ranks on a subvariety agree with those on the closure of its image,
even when the subvariety is singular.
-/

namespace ZilberPink.Coordinates.Variation

open Set

variable {X T : Type} [TopologicalSpace X] [TopologicalSpace T] {n m r : ℕ}
    {M : ProjectiveModel X n} {N : ProjectiveModel T m} {V : Variation M r}

theorem SamePeriodAlongPath.orbitRank_eq {x y : X} (h : V.SamePeriodAlongPath x y) :
    V.pointOrbitRank x = V.pointOrbitRank y := by
  obtain ⟨γ,he⟩ := h
  have hg : (V.transportChange γ).act '' V.markedGroup x x = V.markedGroup y y := by
    rw [← V.pointGroup_transportedFrame]
    exact pointGroup_eq_of_pieces_eq _ _ _ _ _
      ((V.polarized_transportedFrame γ).piece_eq_of_step_eq (V.polarized y y (V.covers y)) he)
  have hh := (V.transportChange γ).rank_of_group_image (V.markedGroup_rational (V.covers x))
    (V.markedGroup_rational (V.covers y)) hg V.label (V.H x x)
  change Filtered.rank (parabolicSpace V.label (V.transportedFrame γ).val) (V.pointLieSpace y) =
    V.pointOrbitRank x at hh
  rw [parabolicSpace_eq_of_step_eq he] at hh
  exact hh.symm

variable [IrreducibleSpace X] [IrreducibleSpace T] (V)
    {f : T → X} {q : X → T} (hf : N.RegularInCharts M f) (hq : M.RegularInCharts N q)
    (h : ∀ x, V.SamePeriodAlongPath x (f (q x))) (ht : N.Smooth)

include h ht in
theorem ranks_of_period_match (Z : Subvariety X) :
    V.data.g Z = (V.pullback hf).data.g (hq.imageClosure Z) ∧
      V.data.a Z = (V.pullback hf).data.a (hq.imageClosure Z) ∧
      V.data.p Z = (V.pullback hf).data.p (hq.imageClosure Z) := by
  let W := V.pullback hf
  let K := W.pullback hq
  have hg : V.dimPointLie = K.dimPointLie := funext fun x => (h x).dim_eq
  have ha : V.pointOrbitRank = K.pointOrbitRank := funext fun x => (h x).orbitRank_eq
  have gg : IsGreatest (V.dimPointLie '' (Z : Set X)) (V.data.g Z) := V.group_isGreatest Z
  have ga := V.domain_isGreatest Z
  rw [hg] at gg
  rw [ha] at ga
  obtain ⟨h₁,h₂⟩ := W.pullback_ranks hq ht Z
  refine ⟨(gg.unique (K.group_isGreatest Z)).trans h₁,
    (ga.unique (K.domain_isGreatest Z)).trans h₂, ?_⟩
  let z := Classical.arbitrary X
  have hV : V.monodromyGroup (f (q z)) ≤ ⊤ := le_top
  have hW : W.monodromyGroup (q z) ≤ ⊤ := le_top
  have hK : K.monodromyGroup z ≤ ⊤ := le_top
  have he : V.chosenPeriodMap hV = K.chosenPeriodMap hK := by
    funext x
    exact ((h x).chosen_eq hV).trans
      ((V.pullback_chosenPeriodMap hf hV hW _).symm.trans (W.pullback_chosenPeriodMap hq hW hK _).symm)
  have hi : V.chosenImage hV Z = K.chosenImage hK Z := by
    unfold chosenImage
    rw [he]
    rfl
  have hp := V.chosenImage_isGreatest hV Z
  rw [hi] at hp
  exact (hp.unique (K.chosenImage_isGreatest hK Z)).trans (W.pullback_period hq ht Z)

end ZilberPink.Coordinates.Variation
