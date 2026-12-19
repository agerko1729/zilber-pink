import ZilberPink.ProperZeroProjection

/-!
# Equations for an image germ with isolated central fiber

The target germ must be covered from arbitrarily small
neighborhoods of the source point. Cutting the graph off
on a compact parameter neighborhood then preserves the
image germ and permits elimination.
-/

namespace ZilberPink.ComplexGerms

open Set Filter Coordinates
open scoped Topology

variable {k d : ℕ} {S : Set (Vec k)} {T : Set (Vec d)} {x : Vec k} {f : Vec k → Vec d}

theorem ZerosAt.target_of_isolated (h : ZerosAt S x) (hf : AnalyticAt ℂ f x)
    (hi : ∀ᶠ t in 𝓝 x, f t = f x → t = x) (hl : ∀ᶠ t in 𝓝 x, t ∈ S → f t ∈ T)
    (hc : ∀ U ∈ 𝓝 x, ∀ᶠ y in 𝓝 (f x), y ∈ T → y ∈ f '' (S ∩ U)) :
    ZerosAt T (f x) := by
  classical
  obtain ⟨K, hk, he, hK⟩ := LocallyCompactSpace.local_compact_nhds x _
    (hf.eventually_analyticAt.and (hi.and hl))
  let E := {p : Vec d × Vec k | p.2 ∈ S ∩ K ∧ f p.2 = p.1}
  have hz (w : Vec k) : ZerosAt E (f x, w) := by
    by_cases hw : w ∈ K
    · by_cases h₀ : w = x
      · subst w
        let F := fun (i : Fin d) (p : Vec d × Vec k) => f p.2 i - p.1 i
        have ha : ZerosAt {p : Vec d × Vec k | f p.2 = p.1} (f x, x) := by
          refine ⟨Finset.univ.image F, ?_, .of_forall fun p => ?_⟩
          · rintro _ hF
            obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hF
            exact (analyticAt_pi_iff.mp (hf.comp_of_eq analyticAt_snd rfl) i).sub
              (analyticAt_pi_iff.mp analyticAt_fst i)
          · simp only [mem_setOf_eq, Finset.forall_mem_image, Finset.mem_univ, true_implies, F,
              sub_eq_zero, funext_iff]
        apply ((h.preimage analyticAt_snd rfl).inter ha).congr
        filter_upwards [(continuous_snd.tendsto (f x, x)).eventually hk] with p hp
        exact ⟨fun h => ⟨⟨h.1, hp⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
      · have hn : f w ≠ f x := fun h => h₀ ((he hw).2.1 h)
        have ht : ContinuousAt (fun p : Vec d × Vec k => f p.2 - p.1) (f x, w) :=
          ((he hw).1.continuousAt.comp continuous_snd.continuousAt).sub continuous_fst.continuousAt
        apply ZerosAt.empty.congr
        filter_upwards [ht.eventually_ne (sub_ne_zero.mpr hn)] with p hp
        exact ⟨False.elim, fun h => hp (sub_eq_zero.mpr h.2)⟩
    · apply ZerosAt.empty.congr
      filter_upwards [(continuous_snd.tendsto (f x, w)).eventually (hK.isClosed.isOpen_compl.mem_nhds hw)]
        with p hp
      exact ⟨False.elim, fun h => hp h.1.2⟩
  apply (zerosAt_projection_of_bounded ⟨K, hK, .of_forall fun _ _ h => h.1.2⟩ hz).congr
  filter_upwards [hc K hk] with y hy
  constructor
  · rintro ⟨t, ⟨hs, hk⟩, ht⟩
    change f t = y at ht
    exact ht ▸ (show f t ∈ T from (he hk).2.2 hs)
  · exact fun h => hy h

end ZilberPink.ComplexGerms
